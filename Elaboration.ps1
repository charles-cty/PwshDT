# A hole has a telescope of permitted locals. Its occurrences supply
# arguments in that order. A type hole can be generalized at a top-level let.
function New-Hole([Term[]] $locals, [bool] $general = $false) {
    $cell = [Hole]@{ Locals = $locals; General = $general }
    New-Node Meta $cell $locals
}

function Assert-Scope($term, $hole, $allowed) {
    if ($term.Kind -eq 'Var' -and !$allowed[$term]) { throw "Variable $term escapes its scope" }
    if ($term.Kind -eq 'Meta') {
        if ($term.Data -eq $hole.Data) { throw 'Occurs check failed' }
        # Restrict a linked hole to the common context. In particular,
        # sibling binders at the same depth are different variables.
        $keep = @()
        for ($i = 0; $i -lt $term.Kids.Length; $i++) {
            if ($allowed[$term.Kids[$i]]) { $keep += $term.Data.Locals[$i] }
        }
        if ($keep.Length -lt $term.Kids.Length) {
            $term.Data.Solution = New-Hole $keep $term.Data.General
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
    $solution = $right.Copy(@{}, $false)
    Assert-Scope $solution $left $inverse
    $left.Data.Solution = $solution.Copy($inverse, $false)
}

# rfl uses the goal's own checked constructor. Its result must repeat
# the last parameter as the sole index of a proposition.
function Expand-Reflexivity($goal) {
    if (!$goal) { throw 'rfl needs an equality goal' }
    $plan = Get-Elimination $goal
    $ctors = $plan.Info.Constructors
    $n = $plan.Params.Length
    if ($plan.Info.Sort -or !$n -or $plan.Info.Arity -ne $n + 1 -or
        $ctors.Length -ne 1 -or $ctors[0].Arity -ne $n) { throw 'Expected an equality family' }
    $ctor = $ctors[0]
    $tel = Get-Telescope $ctor.Type
    if ($tel.Tail.Kids[1] -ne $tel.Binders[-1].Variable) { throw 'Expected a reflexive constructor' }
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
    $fields = @()
    for ($i = $ctor.Offset; $i -lt $ctor.Arity; $i++) {
        $fields += @{ Variable = $target.Data; Domain = $target.Kids[0] }
        $scope = Add-Local $scope $target.Data $target.Kids[0]
        $target = $target.Kids[1]
    }
    $result = Get-Head $target
    # A reachable branch might itself return A -> A. Only synthesize
    # identity when reduction selected our own disjoint constructor arm.
    if ($result.Kind -ne 'Pi' -or $result.Data.Data -ne $absurd) {
        throw "Incomplete branches for $($ctor.Parent)"
    }
    $id = New-Node Lam $result.Data @($result.Kids[0], $result.Data)
    New-Abstraction Lam $fields $id
}

function Expand-Case($term, $scope, $goal) {
    $major = Expand-Term $term.Kids[0] $scope
    $surface = $term.Data
    $family = (Get-Elimination $major.Type).Family
    $rule = [Recursor]@{ Family = $family.Data; Induct = $surface.Induct }
    $plan = Get-Plan $major.Type $rule
    $absurd = [object]::new()
    $missing = $plan.Branches.Length -gt $surface.Names.Length
    $refine = ($missing -or $surface.Refine) -and $surface.Constant -and !$rule.Induct
    if ($missing -and (!$refine -or $plan.Binders.Length -eq 1)) { throw "Incomplete branches for $family" }
    $seen = [Collections.Generic.HashSet[string]]::new()
    foreach ($name in $surface.Names) {
        if (!$seen.Add($name) -or $name -cnotin $plan.Branches.ForEach({ $_.Ref.Data.Name })) {
            throw "Expected branch of $family exactly once, got $name"
        }
    }
    $body = $term.Kids[1]
    $motives = @(foreach ($case in $plan.Cases) {
        if ($surface.Constant) {
            $result = if ($body.Kind -eq 'Hole') { $goal } else { (Expand-Term $body $scope).Term }
            if (!$result) { throw 'Supply a result type for this match' }
            if ($refine) { $result = Get-RefinedGoal $plan $result $major.Term $scope }
            New-Abstraction Lam $case.Binders $result
        } else {
            if ($surface.Motives) { $body = $surface.Motives[$case.Family.Data.Name] }
            if (!$body) { throw "Missing motive for $($case.Family)" }
            $expected = New-Abstraction Pi $case.Binders (New-Hole @())
            (Expand-Term $body $scope $expected).Term
        }
    })
    $branches = @(foreach ($ctor in $plan.Branches) {
        $index = [array]::IndexOf($surface.Names, $ctor.Ref.Data.Name)
        $target = Get-BranchType $ctor $plan $motives $rule.Induct
        if ($index -ge 0) { (Expand-Term $term.Kids[2 + $index] $scope $target).Term }
        elseif ($missing) { New-MissingBranch $ctor $target $scope }
        else { throw "Expected branch $($ctor.Ref)" }
    })
    $core = New-Node Elim $rule (@($major.Term) + $motives + $branches)
    $result = Get-MotiveResult $motives[0] $plan.Params.Length $plan.Type $major.Term
    @{ Term = $core; Type = $result }
}

function Expand-Term($term, $scope, $goal = $null) {
    if ($sites[$term]) { $site.Current = $sites[$term] }
    if ($term.Kind -in 'App','Poly') {
        $call = Get-Spine $term
        if ($call.Head.Kind -eq 'Poly') {
            $ref = Select-Instance $call.Head $call.Arguments $scope
            $term = New-Application $ref $call.Arguments
        }
    }
    $parts = $term.Kids
    $core = $term
    $actual = switch ($term.Kind) {
        Auto {
            $ref = New-Node Const $term.Data
            $fn = $world[$term.Data].Type
            $holes = foreach ($i in 1..$templates[$term.Data]) {
                $hole = New-Hole @($scope.Keys) $true
                $fn = $fn.Open($hole)
                $hole
            }
            $uses.Add(@{ Ref = $ref; Scope = $scope; Holes = @($holes) })
            $core = New-Application $ref $holes
            $fn
        }
        Hole {
            if (!$goal) { throw 'Cannot infer a hole without an expected type' }
            $core = New-Hole @($scope.Keys)
            $goal
        }
        Rfl {
            $core = Expand-Reflexivity $goal
            $goal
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
            if ($fn -and $fn.Kind -notin 'Pi','Meta') { throw "Expected a function type, got $fn" }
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
            if ($fn.Kind -ne 'Pi') { throw "Cannot apply $($op.Term) of type $fn" }
            $arg = Expand-Term $parts[1] $scope $fn.Kids[0]
            $core = New-Node App $null @($op.Term, $arg.Term)
            $fn.Open($arg.Term)
        }
        Let {
            $value = Expand-Term $parts[0] $scope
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

function Get-TypeHoles($term) {
    if ($term.Kind -eq 'Meta' -and $term.Data.General) { $term.Data }
    foreach ($part in $term.Kids) { Get-TypeHoles $part }
}

function Get-DeclaredLevels($term, $goal = $null) {
    $free = @(Get-FreeLevels $term)
    if ($goal) { $free += @(Get-FreeLevels $goal) }
    foreach ($param in $universes.Values) { if ($param -in $free) { $param } }
}

# Return a candidate only. The kernel derives its type from the sealed term.
function Expand-Core($term, $expected = $null, $scope = @{},
                     [switch] $Generalize, [switch] $AsType) {
    $uses = [Collections.Generic.List[object]]::new()
    $expanded = Expand-Term $term $scope $expected
    if ($AsType) { $null = Get-SortLevel $expanded.Type }
    $body = $expanded.Term
    $outer = @{}
    $levels = @()
    if ($Generalize -and !$expected) {
        foreach ($cell in @(Get-TypeHoles ($expanded.Type.Copy(@{}, $false)))) {
            if ($cell.Solution) { continue }
            $var = New-Node Var "T$($outer.Count + 1)"
            # Wrapping a lambda prepends it, reversing the discovery order.
            $level = New-Level param "u$($outer.Count + 1)"
            $levels = @($level) + $levels
            $outer[$var] = New-Node Sort $level
            $cell.Solution = $var
            $body = New-Node Lam $var @($outer[$var], $body)
        }
    }
    $map = @{}
    foreach ($use in $uses) {
        $locals = $outer.Clone()
        foreach ($var in $use.Scope.Keys) { $locals[$var] = $use.Scope[$var].Copy($map, $true) }
        $n = $use.Ref.Data.Levels.Length - $use.Holes.Length
        $argsAt = @($use.Ref.Data.Levels | Select-Object -First $n)
        foreach ($hole in $use.Holes) { $argsAt += Get-Sort ($hole.Copy($map, $true)) $locals }
        $map[$use.Ref] = Get-Instance $use.Ref.Data $argsAt
    }
    @{ Term = $body.Copy($map, $true); Implicit = $outer.Count; Levels = $levels }
}
