# A hole has a telescope of permitted locals. Its occurrences supply
# arguments in that order. A type hole can be generalized at a top-level let.
function New-Hole([Term[]] $locals, [bool] $general = $false) {
    New-Node Meta ([Hole]::new($locals, $general)) $locals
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

function Expand-Case($term, $scope, $goal) {
    $major = Expand-Term $term.Kids[0] $scope
    $plan = Get-Elimination $major.Type
    $surface = $term.Data
    $ctors = $plan.Info.Constructors
    if ($ctors.Length -ne $surface.Names.Length) { throw "Incomplete branches for $($plan.Family)" }
    $body = $term.Kids[1]
    if ($surface.Constant) {
        if ($body.Kind -eq 'Hole') {
            if (!$goal) { throw 'Supply a result type for this match' }
            $motive = New-Abstraction Lam $plan.Binders $goal
        } else {
            $motive = New-Abstraction Lam $plan.Binders (Expand-Term $body $scope).Term
        }
    } else {
        $locals = $scope
        $map = @{}
        $binders = foreach ($binder in $plan.Binders) {
            if ($body.Kind -ne 'Lam') { throw 'Wrong number of motive arguments' }
            $domain = $binder.Domain.Copy($map, $false)
            if ($body.Kids[0].Kind -ne 'Hole') {
                Assert-Equal (Expand-Term $body.Kids[0] $locals).Term $domain -Solve
            }
            $map[$binder.Variable] = $body.Data
            $locals = Add-Local $locals $body.Data $domain
            @{ Variable = $body.Data; Domain = $domain }
            $body = $body.Kids[1]
        }
        $motive = New-Abstraction Lam @($binders) (Expand-Term $body $locals).Term
    }
    $rule = [Recursor]::new($plan.Family.Data, $surface.Induct)
    $branches = @(foreach ($ctor in $ctors) {
        $index = [array]::IndexOf($surface.Names, $ctor.Ref.Data.Name)
        if ($index -lt 0) { throw "Expected branch $($ctor.Ref)" }
        $target = Get-BranchType $ctor $plan.Params $motive $rule.Induct
        (Expand-Term $term.Kids[2 + $index] $scope $target).Term
    })
    $core = New-Node Elim $rule (@($major.Term, $motive) + $branches)
    $result = Get-MotiveResult $motive $plan.Params.Length $plan.Type $major.Term
    @{ Term = $core; Type = $result }
}

function Expand-Term($term, $scope, $goal = $null) {
    if ($sites[$term]) { $site.Current = $sites[$term] }
    $parts = $term.Kids
    $core = $term
    $actual = switch ($term.Kind) {
        Auto {
            $decl = $world[$term.Data]
            $ref = New-Node Const $term.Data
            $fn = $decl.Type
            $holes = foreach ($i in 1..$decl.Implicit) {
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
            $definitions = $definitions.Clone()
            $definitions[$term.Data] = Get-Value $value.Term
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

# Generalized lets default to Type. For a use at Prop or a higher sort
# derive a separate explicit declaration and check it before admission.
function Get-Instance($use, $outer, $map) {
    $locals = $outer.Clone()
    foreach ($var in $use.Scope.Keys) { $locals[$var] = $use.Scope[$var].Copy($map, $true) }
    $levels = @(foreach ($hole in $use.Holes) { Get-Sort ($hole.Copy($map, $true)) $locals })
    if (!($levels -ne 1).Count) { return $use.Ref }
    foreach ($sym in $world.Keys) {
        if ($sym.Name -ceq $use.Ref.Data.Name -and [Linq.Enumerable]::SequenceEqual[long](
            $sym.Levels, [long[]]$levels)) { return New-Node Const $sym }
    }
    # Re-elaborate the source so that nested calls also select the right
    # instance. Only the checked specialization enters the environment.
    $instance = Get-Checked $templates[$use.Ref.Data] -Generalize -Levels $levels
    $sym = [Symbol]::new($use.Ref.Data.Name, $levels)
    $world.Add($sym, @{ Kind = 'Def'; Type = $instance.Type; Body = $instance.Term; Erase = $instance.Erase })
    New-Node Const $sym
}

function Get-Checked($term, $expected = $null, [switch] $Generalize, $scope = @{}, $Levels = @(), [switch] $Run) {
    $uses = [Collections.Generic.List[object]]::new()
    $expanded = Expand-Term $term $scope $expected
    $body = $expanded.Term
    $outer = @{}
    if ($Generalize -and !$expected) {
        foreach ($cell in @(Get-TypeHoles ($expanded.Type.Copy(@{}, $false)))) {
            if ($cell.Solution) { continue }
            $var = New-Node Var "T$($outer.Count + 1)"
            # Wrapping a lambda prepends it, reversing the discovery order.
            $level = if ($Levels.Length) { $Levels[-1 - $outer.Count] } else { 1L }
            $outer[$var] = New-Node Sort $level
            $cell.Solution = $var
            $body = New-Node Lam $var @($outer[$var], $body)
        }
    }
    $map = @{}
    foreach ($use in $uses) { $map[$use.Ref] = Get-Instance $use $outer $map }
    $core = $body.Copy($map, $true)
    $erase = if ($Run -or $Generalize) { @{} }
    $type = Get-TermType $core $scope $erase
    if ($expected) { Assert-Equal $type $expected }
    @{ Term = $core; Type = $type; Implicit = $outer.Count; Erase = $erase }
}
