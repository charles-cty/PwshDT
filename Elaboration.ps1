# A hole has a telescope of permitted locals. Its occurrences supply
# arguments in that order. Depth counts enclosing let right-hand sides,
# independently of the binder context and the universe of a type.
$letDepth = 0
function New-Hole([Term[]] $locals, [bool] $general = $false, $depth = $letDepth) {
    $cell = [Hole]@{ Locals = $locals; General = $general; Depth = $depth }
    New-Node Meta $cell $locals
}

# Only proof search installs a trail. Terms can share a hole across
# several goals, so restore the cell itself, including scope restrictions.
$trail = $null
function Set-Hole($cell, $field, $value) {
    if ($null -ne $trail) { $trail.Push(@{ Cell = $cell; Field = $field; Old = $cell.$field }) }
    $cell.$field = $value
}

function Add-Binding($table, $key, $value) {
    if ($null -ne $trail) { $trail.Push(@{ Table = $table; Key = $key }) }
    $table.Add($key, $value)
}

function Undo-Search($mark) {
    while ($trail.Count -gt $mark) {
        $edit = $trail.Pop()
        if ($edit['Table']) { $edit.Table.Remove($edit.Key) }
        else { $edit.Cell.($edit.Field) = $edit.Old }
    }
}

function Assert-Scope($term, $hole, $allowed) {
    if ($term.Kind -eq 'Var' -and !$allowed[$term]) { throw [ProofFailure]::new("Variable $term escapes its scope") }
    if ($term.Kind -eq 'Meta') {
        if ($term.Data -eq $hole.Data) { throw [ProofFailure]::new('Occurs check failed') }
        if ($term.Data.Depth -gt $hole.Data.Depth) { Set-Hole $term.Data Depth $hole.Data.Depth }
        # Restrict a linked hole to the common context. In particular,
        # sibling binders at the same depth are different variables.
        $keep = @()
        for ($i = 0; $i -lt $term.Kids.Length; $i++) {
            if ($allowed[$term.Kids[$i]]) { $keep += $term.Data.Locals[$i] }
        }
        if ($keep.Length -lt $term.Kids.Length) {
            Set-Hole $term.Data Solution (New-Hole $keep $term.Data.General $term.Data.Depth)
            $term.Data.Solution.Data.Small = $term.Data.Small
        }
        return
    }
    if ($term.Binds()) {
        Assert-Scope $term.Kids[0] $hole $allowed
        $allowed = $allowed.Clone()
        $allowed[$term.Data] = $true
        Assert-Scope $term.Kids[1] $hole $allowed
    } else {
        foreach ($child in $term.Kids) { Assert-Scope $child $hole $allowed }
    }
}

function Resolve-Equation($left, $right) {
    foreach ($side in $left,$right) {
        if ($side.Kind -eq 'Meta' -and $side.Data.Solution) {
            return Assert-Equal $left $right -Solve
        }
    }
    if ($left.Kind -ne 'Meta') { $left, $right = $right, $left }
    if ($right.Kind -eq 'Meta' -and $left.Data -eq $right.Data) {
        for ($i = 0; $i -lt $left.Kids.Length; $i++) {
            Assert-Equal $left.Kids[$i] $right.Kids[$i] -Solve
        }
        return
    }
    $inverse = @{}
    for ($i = 0; $i -lt $left.Kids.Length; $i++) {
        $var = $left.Kids[$i]
        if ($var.Kind -eq 'Var') { $inverse[$var] = $left.Data.Locals[$i] }
    }
    if ($right.Kind -eq 'Meta' -and $left.Data.Small) { Set-Hole $right.Data Small $true }
    $solution = $right.Copy(@{}, $false)
    Assert-Scope $solution $left $inverse
    Set-Hole $left.Data Solution ($solution.Copy($inverse, $false))
}

# Solve a family applied to distinct bound variables by abstraction.
# Other higher-order constraints still require an explicit argument.
function Resolve-Pattern($lhs, $rhs) {
    if ($lhs.Kind -ne 'App') { return $false }
    $app = Get-Spine $lhs
    if ($app.Head.Kind -ne 'Meta' -or $app.Head.Data -eq (Get-Spine $rhs).Head.Data) { return $false }
    $seen = @{}
    $params = @()
    foreach ($arg in $app.Arguments) {
        if ($arg.Kind -ne 'Var' -or !$scope[$arg] -or $seen[$arg] -or $arg -in $app.Head.Kids) {
            return $false
        }
        $seen[$arg] = $true
        $params += @{ Variable = $arg; Domain = $scope[$arg] }
    }
    Resolve-Equation $app.Head (New-Abstraction Lam $params (ConvertTo-Term $rhs))
    $true
}

# rfl uses the goal's own checked constructor. Its result must repeat
# the last parameter as the sole index of a proposition.
function Expand-Reflexivity($goal) {
    if (!$goal) { throw 'rfl needs an equality goal' }
    $plan = Get-Elimination $goal
    $n = $plan.Params.Length
    if (!$plan.Info.K -or !$n -or $plan.Info.Arity -ne $n + 1) { throw [ProofFailure]::new('Expected an equality family') }
    $ctor = $plan.Info.Constructors[0]
    $tel = Get-Telescope $ctor.Type
    if ($tel.Tail.Kids[1] -ne $tel.Binders[-1].Variable) { throw [ProofFailure]::new('Expected a reflexive constructor') }
    New-Application $ctor.Ref $plan.Params
}

# Turn a known index pattern into a type-valued match. For Vec A (S n)
# the S k arm rewrites n to k. Other arms return goal -> goal, inhabited
# by identity at every sort. The kernel still checks every branch.
function New-Refinement($pattern, $index, $goal, $level) {
    if ($pattern.Kind -eq 'Var') { return $goal.Copy(@{ ($pattern) = $index }, $false) }
    $app = Get-Spine (Get-Head $pattern)
    if ($app.Head.Kind -ne 'Const' -or $world[$app.Head.Data].Kind -ne 'Ctor') { return $goal }
    $ctor = $world[$app.Head.Data]
    $parent = $world[$ctor.Parent]
    if (!$parent.Sort -or $parent.Arity -ne $ctor.Offset) { return $goal }
    $params = @($app.Arguments | Select-Object -First $ctor.Offset)
    $family = New-Node Const $ctor.Parent
    $ty = New-Application $family $params
    $motive = New-Node Lam (New-Node Var i) @($ty, (New-Node Sort $level))
    $arms = foreach ($other in $parent.Constructors) {
        $fields = (Get-Telescope $other.Type $params).Binders
        $result = $goal
        if ($other.Tag -ne $ctor.Tag) {
            $result = New-Node Pi (New-Node Var $absurd) @($goal, $goal)
        } else {
            for ($i = 0; $i -lt $fields.Length; $i++) {
                $sub = $app.Arguments[$ctor.Offset + $i]
                $result = New-Refinement $sub $fields[$i].Variable $result $level
            }
        }
        New-Abstraction Lam $fields $result
    }
    $rule = [Recursor]@{ Family = $ctor.Parent }
    New-Node Elim $rule (@($index, $motive) + $arms)
}

function Get-RefinedGoal($plan, $goal, $major, $scope) {
    $level = Get-Sort $goal $scope
    if ($major.Kind -eq 'Var') {
        $goal = $goal.Copy(@{ ($major) = $plan.Binders[-1].Variable }, $false)
    }
    for ($i = 0; $i -lt $plan.Binders.Length - 1; $i++) {
        $pattern = $plan.Arguments[$plan.Params.Length + $i]
        $goal = New-Refinement $pattern $plan.Binders[$i].Variable $goal $level
    }
    $goal
}

function New-MissingBranch($ctor, $target, $scope) {
    $tel = Get-Telescope $target
    foreach ($field in $tel.Binders) { $scope = Add-Local $scope $field.Variable $field.Domain }
    $result = Get-Head $tel.Tail
    # A reachable branch might itself return A -> A. Only synthesize
    # identity when reduction selected our own disjoint constructor arm.
    if ($result.Kind -ne 'Pi' -or $result.Data.Data -ne $absurd) {
        throw "Incomplete branches for $($ctor.Parent)"
    }
    $id = New-Node Lam $result.Data @($result.Kids[0], $result.Data)
    New-Abstraction Lam $tel.Binders $id
}

function Contains-Term($term, $needle) {
    if ($term -eq $needle) { return $true }
    foreach ($kid in $term.Kids) { if (Contains-Term $kid $needle) { return $true } }
    $false
}

function Is-DependentCase($plan, $goal) {
    if (!$goal) { return $false }
    foreach ($index in ($plan.Arguments | Select-Object -Skip $plan.Params.Length)) {
        foreach ($kid in @($index) + @($index.Kids)) {
            if (Contains-Term $goal $kid) { return $true }
        }
    }
    $false
}

function Expand-Case($term, $scope, $goal) {
    $major = Expand-Term $term.Kids[0] $scope
    $surface = $term.Data.Clone()
    $surface.Arms = $surface.Arms.Clone()
    $head = Get-Head $major.Type
    if ($head.Kind -eq 'Meta') { Resolve-Scrutinee $head $surface.Rows $term.Kids[0] }
    $plan = Get-Elimination $major.Type
    $family = $plan.Family
    $rule = [Recursor]@{ Family = $family.Data; Induct = $surface.Induct }
    $plan = Get-Plan $plan $rule
    if ($null -ne $surface.Rows) { Get-PatternArms $surface $term.Kids[0] $plan }
    $absurd = [object]::new()
    $missing = !$surface.Open -and $plan.Branches.Length -gt $surface.Arms.Count
    $refine = ($missing -or $surface.Refine -or ($null -ne $surface.Rows -and @($surface.Rows).Count -eq 1 -and (Is-DependentCase $plan $goal))) -and $surface.Constant -and (!$rule.Induct -or $plan.Cases.Length -eq 1)
    if ($missing -and (!$refine -or $plan.Binders.Length -eq 1)) { throw "Incomplete branches for $family" }
    $tags = @($plan.Branches.ForEach({ $_.Ref.Data.Name }))
    foreach ($name in $surface.Arms.Keys) {
        if ($name -cnotin $tags) { throw "Unexpected branch $name" }
    }
    $body = $term.Kids[1]
    if ($surface.Constant) {
        $result = if ($body.Kind -eq 'Hole') { $goal } else { (Expand-Term $body $scope).Term }
        if (!$result) { $result = New-Hole @($scope.Keys) $true }
        if ($surface.Rec) {
            $vary = @(foreach ($arg in $surface.Rec.Vary) { @{ Variable = $arg; Domain = $scope[$arg] } })
            $result = (New-Abstraction Pi $vary $result).Copy(@{}, $false)
        }
        if ($refine) { $result = Get-RefinedGoal $plan $result $major.Term $scope }
    }
    $motives = @(foreach ($case in $plan.Cases) {
        if ($surface.Constant) { New-Abstraction Lam $case.Binders $result }
        else {
            if ($surface.Motives) { $body = $surface.Motives[$case.Family.Data.Name] }
            if (!$body) { throw "Missing motive for $($case.Family)" }
            $expected = New-Abstraction Pi $case.Binders (New-Hole @())
            (Expand-Term $body $scope $expected).Term
        }
    })
    $branches = @(foreach ($ctor in $plan.Branches) {
        $arm = $surface.Arms[$ctor.Ref.Data.Name]
        $target = Get-BranchType $ctor $plan $motives $rule.Induct
        if ($surface.Open) { New-Goal $target $scope $names }
        elseif ($arm) { (Expand-Term $arm $scope $target).Term }
        else { New-MissingBranch $ctor $target $scope }
    })
    if ($surface.Root) {
        foreach ($row in $surface.Rows) {
            if (!$row.Source.Used) { throw "Expected branch $($row.Source.Tag) only once" }
        }
    }
    $core = New-Node Elim $rule (@($major.Term) + $motives + $branches)
    $result = Get-MotiveResult $motives[0] $plan.Params.Length $plan.Type $major.Term
    if ($surface.Rec) {
        $core = New-Application $core $surface.Rec.Vary
        foreach ($arg in $surface.Rec.Vary) { $result = (Get-Head $result).Open($arg) }
    }
    @{ Term = $core; Type = $result }
}

function Expand-Term($term, $scope, $goal = $null, $instanceHint = $goal) {
    if ($sites[$term]) { $site.Current = $sites[$term] }
    if ($term.Kind -in 'App','Poly') {
        $call = Get-Spine $term
        if ($call.Head.Kind -eq 'Self') {
            return Expand-Term (Expand-RecursiveCall $call) $scope $goal
        }
        if ($call.Head.Kind -eq 'Poly') {
            $ref = Select-Instance $call.Head $call.Arguments $scope $instanceHint
            $term = New-Application $ref $call.Arguments
        }
    }
    $parts = $term.Kids
    $core = $term
    $actual = switch ($term.Kind) {
        { $_ -eq 'Auto' -or ($_ -eq 'Var' -and $schemes[$term]) } {
            $scheme = $schemes[$term]
            $ref = if ($scheme) { $term } else { New-Node Const $term.Data }
            $fn = if ($scheme) { $scheme.Type } else { $world[$term.Data].Type }
            $count = if ($scheme) { $scheme.Levels.Length } else { $term.Data.Implicit }
            $holes = foreach ($i in 1..$count) {
                $hole = New-Hole @($scope.Keys) $true
                $hole.Data.Small = $fn.Kids[0].Data -eq 1
                $fn = $fn.Open($hole)
                $hole
            }
            $core = New-Application $ref $holes
            $flex = @($holes.Where({ !$_.Data.Small }))
            if ($flex.Length) {
                $uses.Add(@{ Ref = $ref; Scope = $scope; Holes = $flex; Scheme = $scheme; Call = $core })
            }
            $fn
        }
        Hole {
            if (!$goal) { throw 'Cannot infer a hole without an expected type' }
            $small = $term.Data -eq 'implicit' -and $goal.Kind -eq 'Sort' -and $goal.Data -eq 1
            $core = New-Hole @($scope.Keys) $small
            $core.Data.Small = $small
            $goal
        }
        Goal {
            if (!$goal) { throw 'Cannot refine without a target' }
            $core = New-Goal $goal $scope $term.Data
            $goal
        }
        Proof {
            if ($null -ne $scripts) {
                $core = New-Goal $goal $scope $term.Data.Names
                $scripts.Add(@{ Op = 'Focus'; Goal = $pending[-1]; Steps = $term.Data.Steps; Solve = $true })
                $goal
                break
            }
            $result = Invoke-Proof $term.Data $scope $goal
            $core = $result.Term
            $result.Type
        }
        Pi {
            $domain = Expand-Term $parts[0] $scope
            $locals = Add-Local $scope $term.Data $domain.Term
            $body = Expand-Term $parts[1] $locals
            $core = New-Node Pi $term.Data @($domain.Term, $body.Term)
            Get-ProductSort (Get-SortLevel $domain.Type) (Get-SortLevel $body.Type)
        }
        Lam {
            $fn = if ($goal) { Get-Head $goal }
            if ($fn -and $fn.Kind -notin 'Pi','Meta') { throw [ProofFailure]::new("Expected a function type, got $fn") }
            if ($parts[0].Kind -ne 'Hole') {
                $domain = (Expand-Term $parts[0] $scope).Term
            } elseif ($fn -and $fn.Kind -eq 'Pi') { $domain = $fn.Kids[0] }
            else { $domain = New-Hole @($scope.Keys) $true }
            $locals = Add-Local $scope $term.Data $domain
            $target = if ($fn -and $fn.Kind -eq 'Pi') { $fn.Open($term.Data) }
            $body = Expand-Term $parts[1] $locals $target
            $core = New-Node Lam $term.Data @($domain, $body.Term)
            New-Node Pi $term.Data @($domain, $body.Type)
        }
        App {
            $op = Expand-Term $parts[0] $scope
            $fn = Get-Head $op.Type
            if ($fn.Kind -eq 'Meta') {
                $a = New-Hole $fn.Kids $true
                $b = New-Hole $fn.Kids $true
                $product = New-Node Pi (New-Node Var _) @($a, $b)
                Resolve-Equation $fn $product
                $fn = $product
            }
            if ($fn.Kind -ne 'Pi') { throw [ProofFailure]::new("Cannot apply $($op.Term) of type $fn") }
            $arg = Expand-Term $parts[1] $scope $fn.Kids[0]
            $core = New-Node App $null @($op.Term, $arg.Term)
            $fn.Open($arg.Term)
        }
        Let {
            $value = Expand-Binding $parts[0] $scope
            if ($value.Levels.Length) { Add-Binding $schemes $term.Data $value }
            $locals = Add-Local $scope $term.Data $value.Type
            $definitions = Add-Local $definitions $term.Data (Get-Value $value.Term)
            $body = Expand-Term $parts[1] $locals $goal
            $core = New-Node Let $term.Data @($value.Term, $body.Term)
            $body.Type.Copy(@{ ($term.Data) = $value.Term }, $false)
        }
        Case {
            $case = Expand-Case $term $scope $goal
            $core = $case.Term
            $case.Type
        }
        default { Get-TermType $term $scope }
    }
    if ($goal) { Assert-Equal $actual $goal -Solve }
    @{ Term = $core; Type = $actual }
}

function Get-Holes($term, $general = $true) {
    if ($term.Kind -eq 'Meta' -and $term.Data.General -eq $general) { $term.Data }
    foreach ($part in $term.Kids) { Get-Holes $part $general }
}

# Abstract only holes that did not escape into an enclosing binding.
# A scheme is an ordinary explicit lambda in Core, including for local lets.
function Expand-Binding($term, $scope) {
    $letDepth++
    $value = Expand-Term $term $scope
    $value.Levels = @()
    foreach ($cell in @(Get-Holes ($value.Type.Copy(@{}, $false)))) {
        if ($cell.Solution -or $cell.Depth -lt $letDepth) { continue }
        $n = $value.Levels.Length + 1
        $var = New-Node Var "T$n"
        $level = if ($cell.Small) { 1L } else { New-Level param "u$n" }
        Add-Binding $outer $var (New-Node Sort $level)
        Set-Hole $cell Solution $var
        $value.Levels = @($level) + $value.Levels
        $value.Term = New-Node Lam $var @($outer[$var], $value.Term)
        $value.Type = New-Node Pi $var @($outer[$var], $value.Type)
    }
    $value
}

# Return a candidate only. The kernel derives its type from the sealed term.
function Expand-Core($term, $expected = $null, $scope = [ordered]@{},
                     [switch] $Generalize, [switch] $AsType) {
    $uses = [Collections.Generic.List[object]]::new()
    $outer = @{}
    $schemes = @{}
    if ($Generalize -and !$expected) { $expanded = Expand-Binding $term $scope }
    else {
        $expanded = Expand-Term $term $scope $expected
        $expanded.Levels = @()
    }
    if ($AsType) { $null = Get-SortLevel $expanded.Type }
    $map = @{}
    foreach ($use in $uses) {
        $locals = $outer.Clone()
        foreach ($var in $use.Scope.Keys) { $locals[$var] = $use.Scope[$var].Copy($map, $true) }
        $levels = @(foreach ($hole in $use.Holes) { Get-Sort ($hole.Copy($map, $true)) $locals })
        if ($use.Scheme) {
            # Local Pis quantify types at fixed universes. Share one Type
            # instance and specialize uses at other universe levels.
            $scheme = $use.Scheme
            if (($levels -ne 1).Count) {
                $subst = @{}
                $params = @($scheme.Levels -ne 1)
                for ($i = 0; $i -lt $levels.Length; $i++) { $subst[$params[$i]] = $levels[$i] }
                $op = $use.Call
                while ($op.Kids[0].Kind -eq 'App') { $op = $op.Kids[0] }
                $op.Kids[0] = Set-Levels ($scheme.Term.Copy($map, $true)) $subst
            }
        } else {
            $n = $use.Ref.Data.Levels.Length - $levels.Length
            $prefix = @($use.Ref.Data.Levels | Select-Object -First $n)
            $map[$use.Ref] = Get-Instance $use.Ref.Data ($prefix + $levels)
        }
    }
    $body = $expanded.Term.Copy($map, $true)
    if ($schemes.Count) {
        $defaults = @{}
        foreach ($scheme in $schemes.Values) {
            foreach ($level in ($scheme.Levels -ne 1)) { $defaults[$level] = 1L }
        }
        $body = Set-Levels $body $defaults
    }
    @{ Term = $body; Levels = $expanded.Levels }
}
