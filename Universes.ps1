# Concrete sorts stay integers. A parameter is rigid, even when two
# declarations use the same spelling for it.
function New-Level($op, $a, $b = $null) {
    if ($op -eq 'succ' -and $a -isnot [Level]) {
        if ($a -ge [long]::MaxValue) { throw 'Universe overflow' }
        return 1L + $a
    }
    if ($op -in 'max','imax') {
        if (!$b) { return $op -eq 'max' ? $a : 0L }
        if (!$a -or $a -eq $b) { return $b }
        if ($b -isnot [Level] -or $b.Op -eq 'succ') { $op = 'max' }
        if ($a -isnot [Level] -and $b -isnot [Level]) { return [Math]::Max([long]$a,[long]$b) }
    }
    [Level]@{ Op = $op; Left = $a; Right = $b }
}

function Resolve-Level($level, $map) {
    if ($level -isnot [Level]) { return $level }
    if ($level.Op -eq 'param') { return $map[$level] ?? $level }
    New-Level $level.Op (Resolve-Level $level.Left $map) (Resolve-Level $level.Right $map)
}

# For inequalities only split on parameters that can make an imax
# range zero. Other parameters remain unbounded affine variables.
function Get-Parameters($level, $guardsOnly = $false) {
    if ($level -isnot [Level]) { return }
    if ($level.Op -eq 'param') {
        if (!$guardsOnly) { $level }
        return
    }
    if ($level.Op -notin 'succ','max','imax') { throw "Invalid universe operator $($level.Op)" }
    Get-Parameters $level.Left $guardsOnly
    Get-Parameters $level.Right ($guardsOnly -and $level.Op -ne 'imax')
}

# Once the zero tests of imax are known, a level is the maximum of
# a constant and terms u + k. Compare the minimum and every slope.
function Get-Bounds($level, $positive, [long] $offset = 0) {
    if ($level -isnot [Level]) { return @{ Min = [decimal]$level + $offset } }
    if ($level.Op -eq 'param') {
        if ($positive[$level] -eq $false) { return @{ Min = $offset } }
        $n = $offset + [int]$positive[$level]
        return @{ Min = $n; ($level) = $n }
    }
    if ($level.Op -eq 'succ') { return Get-Bounds $level.Left $positive ($offset + 1) }
    $bounds = Get-Bounds $level.Right $positive $offset
    if ($level.Op -eq 'imax' -and $bounds.Min -eq $offset) { return $bounds }
    $left = Get-Bounds $level.Left $positive $offset
    foreach ($key in $left.Keys) {
        if ($left[$key] -gt $bounds[$key]) { $bounds[$key] = $left[$key] }
    }
    $bounds
}

function Test-Bound($a, $b, $positive = @{}) {
    if ($a -isnot [Level] -and $b -isnot [Level]) { return $a -le $b }
    foreach ($expr in $a,$b) {
        foreach ($param in (Get-Parameters $expr $true)) {
            if (!$positive.ContainsKey($param)) {
                return (Test-Bound $a $b ($positive + @{ ($param) = $false })) -and
                       (Test-Bound $a $b ($positive + @{ ($param) = $true }))
            }
        }
    }
    $left = Get-Bounds $a $positive
    $right = Get-Bounds $b $positive
    foreach ($key in $left.Keys) {
        if ($left[$key] -gt $right[$key]) { return $false }
    }
    $true
}

function Test-Level($a, $b) {
    ($a -eq $b) -or ((Test-Bound $a $b) -and (Test-Bound $b $a))
}

function Read-Level($node) {
    if ($node -is [ParenExpressionAst]) {
        $words = Read-Words $node.Pipeline
        $op = $words[0].Extent.Text
        if ($op -ceq 'succ' -and $words.Count -eq 2) { return New-Level succ (Read-Level $words[1]) }
        if ($op -cin 'max','imax' -and $words.Count -eq 3) {
            return New-Level $op (Read-Level $words[1]) (Read-Level $words[2])
        }
    } elseif ($node -is [ConstantExpressionAst] -and $node.Value -is [int] -and $node.Value -ge 0) {
        return [long]$node.Value
    } elseif ($universes[$node.Extent.Text]) { return $universes[$node.Extent.Text] }
    throw "Invalid universe $node"
}

function Get-DeclaredLevels($terms, $implicit = @()) {
    # Explicit levels come first. ML instantiation expects its levels last.
    $free = [ordered]@{}
    foreach ($term in $terms) {
        if ($term) { foreach ($param in (Get-FreeLevels $term)) { $free[$param] = $true } }
    }
    foreach ($param in $universes.psbase.Values) {
        if ($free.Contains($param)) { $free.Remove($param); $param }
    }
    foreach ($param in $free.Keys) { if ($param -notin $implicit) { $param } }
    $implicit -ne 1
}

function Get-FreeLevels($term) {
    if ($term.Kind -eq 'Sort') { Get-Parameters $term.Data }
    if ($term.Kind -eq 'Const') {
        foreach ($level in $term.Data.Levels) { Get-Parameters $level }
    }
    if ($term.Kind -eq 'Elim') {
        foreach ($level in $term.Data.Family.Levels) { Get-Parameters $level }
    }
    foreach ($part in $term.Kids) { Get-FreeLevels $part }
}

# Substitute into checked Core, including references to earlier instances.
# Keep the original binders. Only the universe namespace changes.
function Set-Levels($term, $map) {
    switch ($term.Kind) {
        Var { return $term }
        Sort { return New-Node Sort (Resolve-Level $term.Data $map) }
        Const {
            if ($map[$term.Data]) { return $map[$term.Data] }
            if (!$term.Data.Levels.Length) { return $term }
            $argsAt = @(foreach ($u in $term.Data.Levels) { Resolve-Level $u $map })
            return Get-Instance $term.Data.Origin $argsAt
        }
    }
    $data = $term.Data
    if ($term.Kind -eq 'Elim') {
        $family = Set-Levels (New-Node Const $data.Family) $map
        $data = [Recursor]@{ Family = $family.Data; Focus = $data.Focus; Induct = $data.Induct }
    }
    $kids = foreach ($kid in $term.Kids) { Set-Levels $kid $map }
    New-Node $term.Kind $data $kids
}

function Get-Instance($symbol, $levels) {
    if ($levels.Length -ne $symbol.Levels.Length) { throw "Wrong universe arity for $symbol" }
    foreach ($key in $world.Keys) {
        if ($key.Origin -ne $symbol) { continue }
        $i = 0
        while ($i -lt $levels.Length -and (Test-Level $key.Levels[$i] $levels[$i])) { $i++ }
        if ($i -eq $levels.Length) { return New-Node Const $key }
    }
    $map = @{}
    for ($i = 0; $i -lt $levels.Length; $i++) { $map[$symbol.Levels[$i]] = $levels[$i] }
    $decl = $world[$symbol]
    if ($decl.Kind -notin 'Ctor','Family') {
        $key = [Symbol]::new($symbol.Name, $levels)
        $key.Origin = $symbol
        $type = Set-Levels $decl.Type $map
        if (!$decl['Body']) { return Add-Postulate $key $type $decl.Kind $decl.Standard }
        return Add-Definition $key (Set-Levels $decl.Body $map) $type $decl.Kind $decl.Noncomputable
    }
    if ($decl.Kind -eq 'Ctor') {
        $family = Get-Instance $decl.Parent $levels
        return $world[$family.Data].Constructors[$decl.Tag].Ref
    }
    if ($null -eq $decl.Constructors) { throw 'Nonuniform recursive universe' }
    $block = @(foreach ($item in $decl.Block) {
        $origin = $item.Family.Data
        $info = $world[$origin]
        $type = Set-Levels $info.Type $map
        $family = New-Family $origin.Name $type $info.Parameters.Length
        $family.Data.Origin = $origin
        $family.Data.Levels = $levels
        $map[$origin] = $family
        @{ Family = $family; Source = $item }
    })
    foreach ($item in $block) {
        $item.Constructors = @(foreach ($entry in $item.Source.Constructors) {
            @{ Name = $entry.Name; Type = Set-Levels $entry.Type $map }
        })
    }
    Complete-Block $block
    $map[$symbol]
}

function Add-LevelConstraint($map, $symbol, $target, $level) {
    while ($target -is [Level] -and $target.Op -eq 'succ') {
        if ($level -is [Level] -and $level.Op -eq 'succ') { $level = $level.Left }
        elseif ($level -isnot [Level] -and $level) { $level-- }
        else { break }
        $target = $target.Left
    }
    if ($target -is [Level] -and $target.Op -eq 'param') {
        if ($map.ContainsKey($target) -and !(Test-Level $level $map[$target])) {
            throw [ProofFailure]::new("Conflicting universe constraints for $symbol")
        }
        $map[$target] = $level
    }
}

# Infer levels from arguments whose expected type is Sort u or Type u.
# A compound constraint can be verified once the other arguments fix
# its variables. The explicit (at f u ...) form resolves ambiguous uses.
function Select-Instance($head, $arguments, $scope, $goal) {
    $symbol = $head.Data
    $decl = $world[$symbol]
    if ($goal -and $decl.Kind -eq 'Ctor') {
        $expected = (Get-Spine (Get-Head $goal)).Head
        if ($expected.Kind -eq 'Const' -and $expected.Data.Origin -eq $decl.Parent) {
            return Get-Instance $symbol $expected.Data.Levels
        }
    }
    $type = $decl.Type
    $map = @{}
    $unknown = @{}
    $types = @{}
    foreach ($arg in $arguments) {
        if ($type.Kind -ne 'Pi') { break }
        $domain = $type.Kids[0]
        $binder = $type.Data
        $type = $type.Kids[1]
        if ($domain.Kind -eq 'Sort' -and $domain.Data -is [Level]) {
            $target = $domain.Data
            if ($arg.Kind -in 'Hole','Goal') {
                $unknown[$binder] = $target
                continue
            }
            $actual = Expand-Term $arg $scope
            $types[$binder] = $actual.Term
            $level = Get-SortLevel $actual.Type
        } elseif ($domain.Kind -eq 'Pi' -and $types[$domain.Kids[0]] -and
                  $domain.Kids[1].Kind -eq 'Sort' -and $domain.Kids[1].Data -is [Level] -and $arg.Kind -ne 'Hole') {
            # Infer the result universe of a family B : A -> Sort v, as in funext.
            $target = $domain.Kids[1].Data
            $family = New-Node Pi $domain.Data @($types[$domain.Kids[0]], (New-Hole @()))
            $level = Get-SortLevel (Get-Head (Expand-Term $arg $scope $family).Type).Kids[1]
        } elseif ($unknown[$domain] -and $arg.Kind -notin 'Hole','Goal','Lam','Proof') {
            $target = $unknown[$domain]
            $level = Get-Sort (Expand-Term $arg $scope).Type $scope
        } elseif ($domain.Kind -eq 'App' -and $arg.Kind -notin 'Hole','Goal','Lam','Proof' -and $unknown.Count) {
            # For a parameter hidden inside List A, recover A's sort
            # from the matching argument of the actual family instance.
            $want = Get-Spine $domain
            $have = Get-Spine (Get-Head (Expand-Term $arg $scope).Type)
            if ($want.Head.Kind -ne 'Const' -or $have.Head.Kind -ne 'Const' -or
                $want.Head.Data.Origin -ne $have.Head.Data.Origin) { continue }
            for ($i = 0; $i -lt $want.Arguments.Length; $i++) {
                $target = $unknown[$want.Arguments[$i]]
                if ($target -and $i -lt $have.Arguments.Length) {
                    Add-LevelConstraint $map $symbol $target (Get-Sort $have.Arguments[$i] $scope)
                }
            }
            continue
        } else { continue }
        Add-LevelConstraint $map $symbol $target $level
    }
    # An expected function type can fix the levels of a partial application.
    while ($goal -and $type.Kind -eq 'Pi' -and $goal.Kind -eq 'Pi') {
        if ($type.Kids[0].Kind -eq 'Sort' -and $goal.Kids[0].Kind -eq 'Sort') {
            Add-LevelConstraint $map $symbol $type.Kids[0].Data $goal.Kids[0].Data
        }
        $type = $type.Kids[1]
        $goal = $goal.Kids[1]
    }
    # Each use owns its unsolved levels. Never capture the declaration's rigid parameters.
    $levels = @(foreach ($param in $symbol.Levels) {
        $map[$param] ?? (New-Level param $param.Left)
    })
    Get-Instance $symbol $levels
}
