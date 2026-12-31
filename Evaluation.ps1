# Evaluation uses closures for both functions and dependent products.
# An open application or elimination stays neutral until its
# head becomes known. Only quotation traverses bodies under binders.
function Open-Closure($closure, $arg) {
    $env = $closure.Data.Env.Clone()
    $env[$closure.Data.Binder] = $arg
    Get-Value $closure.Kids[1] $env
}

function Apply-Value($fn, $arg) {
    if ($fn.Kind -eq 'Recur') { return Invoke-Eliminator $fn.Data $arg $fn.Kids }
    if ($fn.Kind -eq 'Lambda') { return Open-Closure $fn $arg }
    # A lift or induction reduces only on a constructed quotient. Keep
    # neutral arguments intact so the equation also holds under binders.
    $call = New-Node App $null @($fn, $arg)
    if ($fn.Kind -ne 'App' -or $arg.Kind -ne 'App') { return $call }
    $q = Get-Spine $arg
    if ($q.Head.Kind -ne 'Const' -or $q.Arguments.Length -ne 3 -or
        $world[$q.Head.Data].Kind -ne 'Quot.mk') { return $call }
    $app = Get-Spine $fn
    if ($app.Head.Kind -ne 'Const') { return $call }
    $kind = $world[$app.Head.Data].Kind
    if (($kind -eq 'Quot.lift' -and $app.Arguments.Length -eq 5) -or
        ($kind -eq 'Quot.ind' -and $app.Arguments.Length -eq 4)) {
        return Apply-Value $app.Arguments[3] $q.Arguments[2]
    }
    $call
}

function Invoke-Eliminator($rule, $major, $minors) {
    $group = $world[$rule.Family].Group
    if (!$rule.Induct) { $group = @($group[0]) }
    $case = $group[$rule.Focus]
    $app = Get-Spine $major
    if ($app.Head.Kind -ne 'Const' -or $world[$app.Head.Data].Kind -ne 'Ctor') {
        # K contracts a neutral proof only when the fieldless constructor
        # at these parameters really has the major premise's indices.
        $family = $world[$case.Family.Data]
        if ($family.K -and $group.Length -eq 1) {
            $type = Get-ValueType $major
            if ($type) {
                $plan = Get-Elimination $type
                $target = (Get-Telescope $family.Constructors[0].Type $plan.Params).Tail
                if (Test-Conversion (Get-Value $target) (Get-Value $type)) { return $minors[1] }
            }
        }
        return New-Node Elim $rule (@($major) + $minors)
    }
    $ctor = $case.Branches[$world[$app.Head.Data].Tag]
    $branch = $minors[$group.Length + $ctor.Number]
    for ($i = $ctor.Offset; $i -lt $ctor.Binders.Length; $i++) {
        $branch = Apply-Value $branch $app.Arguments[$i]
    }
    if ($rule.Induct) {
        foreach ($rec in $ctor.Recursive) {
            $child = $app.Arguments[$ctor.Offset + $rec.Index]
            $next = [Recursor]@{ Family = $rule.Family; Focus = $rec.Target; Induct = $true }
            if (!$rec.Function) { $ih = Invoke-Eliminator $next $child $minors }
            else {
                # Delay descent until the branch supplies all function arguments.
                $env = @{}
                for ($i = 0; $i -lt $ctor.Binders.Length; $i++) {
                    $env[$ctor.Binders[$i].Variable] = $app.Arguments[$i]
                }
                $field = $ctor.Binders[$ctor.Offset + $rec.Index]
                $path = Get-Telescope (ConvertTo-Term (Get-Value $field.Domain $env))
                $call = New-Node Var recur
                $env[$call] = New-Node Recur $next $minors
                $value = New-Application $field.Variable @($path.Binders.ForEach('Variable'))
                $ih = Get-Value (New-Abstraction Lam $path.Binders (New-Application $call $value)) $env
            }
            $branch = Apply-Value $branch $ih
        }
    }
    $branch
}

function Get-Value($term, $env = $definitions) {
    $parts = $term.Kids
    switch ($term.Kind) {
        Var { $env[$term] ?? $term }
        Const {
            $decl = $world[$term.Data]
            if ($decl.Kind -eq 'Def') { Get-Value $decl.Body @{} }
            else { $term }
        }
        Sort { $term }
        Meta {
            if ($term.Data.Solution) { return Get-Value ($term.Copy(@{}, $false)) $env }
            $spine = @(foreach ($arg in $parts) { Get-Value $arg $env })
            New-Node Meta $term.Data $spine
        }
        { $_ -in 'Lam','Pi' } {
            $kind = if ($term.Kind -eq 'Pi') { 'Product' } else { 'Lambda' }
            $closure = @{ Env = $env; Binder = $term.Data }
            New-Node $kind $closure @((Get-Value $parts[0] $env), $parts[1])
        }
        Let {
            $locals = $env.Clone()
            $locals[$term.Data] = Get-Value $parts[0] $env
            Get-Value $parts[1] $locals
        }
        App { Apply-Value (Get-Value $parts[0] $env) (Get-Value $parts[1] $env) }
        Elim {
            $major = Get-Value $parts[0] $env
            $minors = @(foreach ($arg in ($parts | Select-Object -Skip 1)) { Get-Value $arg $env })
            Invoke-Eliminator $term.Data $major $minors
        }
        default { throw "Cannot evaluate $($term.Kind)" }
    }
}

function ConvertTo-Term($value) {
    if ($value.Kind -in 'Lambda','Product') {
        $kind = if ($value.Kind -eq 'Product') { 'Pi' } else { 'Lam' }
        $var = New-Node Var $value.Data.Binder.Data
        $domain = ConvertTo-Term $value.Kids[0]
        $scope = Add-Local $scope $var $domain
        $body = ConvertTo-Term (Open-Closure $value $var)
        return New-Node $kind $var @($domain, $body)
    }
    if (!$value.Kids.Length) { return $value }
    $kids = foreach ($child in $value.Kids) { ConvertTo-Term $child }
    New-Node $value.Kind $value.Data $kids
}

function Get-Head($term) {
    if ($term.Kind -in 'Pi','Sort','Lam') { return $term }
    $head = $term
    while ($head.Kind -eq 'App') { $head = $head.Kids[0] }
    if ($head.Kind -eq 'Const' -and $world[$head.Data].Kind -notin 'Def','Quot.lift','Quot.ind') { return $term }
    ConvertTo-Term (Get-Value $term)
}

# Read the type of an already checked value. During elaboration a neutral
# head can still be a hole. Never solve an equation to make K applicable.
function Get-ValueType($value) {
    switch ($value.Kind) {
        Var { $scope[$value] }
        Const { $world[$value.Data].Type }
        App {
            $type = Get-ValueType $value.Kids[0]
            if ($type) {
                $fn = Get-Head $type
                if ($fn.Kind -eq 'Pi') { $fn.Open((ConvertTo-Term $value.Kids[1])) }
            }
        }
        Elim {
            $type = Get-ValueType $value.Kids[0]
            if ($type) {
                $case = $world[$value.Data.Family].Group[$value.Data.Focus]
                $offset = $case.Params.Length
                Get-MotiveResult (ConvertTo-Term $value.Kids[1 + $value.Data.Focus]) $offset (Get-Head $type) (ConvertTo-Term $value.Kids[0])
            }
        }
        Lambda { Get-TermType (ConvertTo-Term $value) $scope }
    }
}

# Like $definitions, $scope is local to the traversal. A neutral used to
# open a closure needs a type for proof comparison and K under binders.
function Test-Shape($left, $right, $solve) {
    if ($right.Kind -eq 'Lambda') { $left, $right = $right, $left }
    if ($left.Kind -eq 'Lambda' -or ($left.Kind -eq 'Product' -and $right.Kind -eq 'Product')) {
        $domain = $left.Kids[0]
        $eta = $right.Kind -ne $left.Kind
        if ($eta) {
            $type = Get-ValueType $right
            if (!$type -or ($fn = Get-Head $type).Kind -ne 'Pi') { return $false }
            $other = Get-Value $fn.Kids[0]
        } else { $other = $right.Kids[0] }
        if (!(Test-Conversion $domain $other $solve)) { return $false }
        $x = New-Node Var $left.Data.Binder.Data
        $scope = Add-Local $scope $x (ConvertTo-Term $domain)
        $body = if ($eta) { Apply-Value $right $x } else { Open-Closure $right $x }
        return Test-Conversion (Open-Closure $left $x) $body $solve
    }
    if ($left.Kind -ne $right.Kind) { return $false }
    switch ($left.Kind) {
        Sort { return Test-Level $left.Data $right.Data }
        Const { return $left.Data -eq $right.Data }
        { $_ -in 'App','Elim','Meta' } {
            if ($left.Kind -eq 'Meta' -and $left.Data -ne $right.Data) { return $false }
            if ($left.Kind -eq 'Elim' -and ($left.Data.Family -ne $right.Data.Family -or
                $left.Data.Focus -ne $right.Data.Focus -or $left.Data.Induct -ne $right.Data.Induct)) { return $false }
            if ($left.Kids.Length -ne $right.Kids.Length) { return $false }
            for ($i = 0; $i -lt $left.Kids.Length; $i++) {
                if (!(Test-Conversion $left.Kids[$i] $right.Kids[$i] $solve)) { return $false }
            }
            return $true
        }
    }
    $false
}

function Test-Conversion($left, $right, $solve = $false) {
    if ($left -eq $right) { return $true }
    if ($solve -and ($left.Kind -eq 'Meta' -or $right.Kind -eq 'Meta')) {
        Resolve-Equation (ConvertTo-Term $left) (ConvertTo-Term $right)
        return $true
    }
    if ($solve -and ((Resolve-Pattern $left $right) -or (Resolve-Pattern $right $left))) { return $true }
    if (Test-Shape $left $right $solve) { return $true }
    # A proof's type lives in Prop. Two propositions themselves live
    # one universe higher, so this rule cannot equate arbitrary propositions.
    $p = Get-ValueType $left
    if (!$p -or (Get-Sort $p $scope) -ne 0) { return $false }
    $q = Get-ValueType $right
    $q -and (Test-Conversion (Get-Value $p) (Get-Value $q) $solve)
}

function Assert-Equal($left, $right, [switch] $Solve) {
    # Preserve source aliases in inferred types when the head is already neutral.
    if ($Solve -and $right.Kind -eq 'Meta' -and !$right.Data.Solution -and
        $left.Kind -eq 'App' -and (Get-Head $left) -eq $left) {
        return Resolve-Equation $right $left
    }
    if ($left -eq $right -or (Test-Conversion (Get-Value $left) (Get-Value $right) $Solve)) { return }
    if ($left.Kind -eq 'Var' -and $right.Kind -eq 'Var' -and $left.Data -ceq $right.Data) {
        throw [ProofFailure]::new("Type mismatch. Two different binders are named $left")
    }
    throw [ProofFailure]::new("Type mismatch. Got $left, expected $right")
}
