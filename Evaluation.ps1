# Evaluation uses closures for both functions and dependent products.
# An open application or elimination stays neutral until its
# head becomes known. Only quotation traverses bodies under binders.
function Open-Closure($closure, $arg) {
    $env = $closure.Data.Env.Clone()
    $env[$closure.Data.Binder] = $arg
    Get-Value $closure.Kids[1] $env
}

function Apply-Value($fn, $arg) {
    if ($fn.Kind -eq 'Lambda') { return Open-Closure $fn $arg }
    New-Node App $null @($fn, $arg)
}

function Invoke-Eliminator($rule, $major, $minors) {
    $app = Get-Spine $major
    if ($app.Head.Kind -ne 'Const' -or $world[$app.Head.Data].Kind -ne 'Ctor') {
        return New-Node Elim $rule (@($major) + $minors)
    }
    $ctor = $world[$app.Head.Data]
    $branch = $minors[1 + $ctor.Tag]
    for ($i = $ctor.Offset; $i -lt $ctor.Arity; $i++) {
        $branch = Apply-Value $branch $app.Arguments[$i]
    }
    if ($rule.Induct) {
        foreach ($i in $ctor.Recursive) {
            $ih = Invoke-Eliminator $rule $app.Arguments[$ctor.Offset + $i] $minors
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
        $body = ConvertTo-Term (Open-Closure $value $var)
        return New-Node $kind $var @((ConvertTo-Term $value.Kids[0]), $body)
    }
    if (!$value.Kids.Length) { return $value }
    $kids = foreach ($child in $value.Kids) { ConvertTo-Term $child }
    New-Node $value.Kind $value.Data $kids
}

function Get-Head($term) {
    if ($term.Kind -in 'Pi','Sort','Lam') { return $term }
    if ($term.Kind -eq 'Const' -and $world[$term.Data].Kind -ne 'Def') { return $term }
    if ($term.Kind -eq 'App') {
        $app = Get-Spine $term
        if ($app.Head.Kind -eq 'Const' -and $world[$app.Head.Data].Kind -ne 'Def') { return $term }
    }
    ConvertTo-Term (Get-Value $term)
}

# Conversion compares closures at the same fresh neutral. Only elaboration
# supplies a solver. The kernel never assigns or accepts a metavariable.
function Compare-Value($left, $right, $solve) {
    if ($left -eq $right) { return }
    if ($solve -and ($left.Kind -eq 'Meta' -or $right.Kind -eq 'Meta')) {
        return Resolve-Equation (ConvertTo-Term $left) (ConvertTo-Term $right)
    }
    if ($left.Kind -eq $right.Kind) {
        switch ($left.Kind) {
            Sort { if ($left.Data -eq $right.Data) { return } }
            Const { if ($left.Data -eq $right.Data) { return } }
            { $_ -in 'Lambda','Product' } {
                Compare-Value $left.Kids[0] $right.Kids[0] $solve
                $x = New-Node Var $left.Data.Binder.Data
                Compare-Value (Open-Closure $left $x) (Open-Closure $right $x) $solve
                return
            }
            { $_ -in 'App','Elim' } {
                if ($left.Kind -eq 'Elim' -and ($left.Data.Family -ne $right.Data.Family -or
                    $left.Data.Induct -ne $right.Data.Induct)) { break }
                if ($left.Kids.Length -ne $right.Kids.Length) { break }
                for ($i = 0; $i -lt $left.Kids.Length; $i++) {
                    Compare-Value $left.Kids[$i] $right.Kids[$i] $solve
                }
                return
            }
        }
    }
    $actual = ConvertTo-Term $left
    $expected = ConvertTo-Term $right
    if ($actual.Kind -eq 'Var' -and $expected.Kind -eq 'Var' -and $actual.Data -ceq $expected.Data) {
        throw "Type mismatch. Two different binders are named $actual"
    }
    throw "Type mismatch. Got $actual, expected $expected"
}

function Assert-Equal($left, $right, [switch] $Solve) {
    # Preserve source aliases in inferred types when the head is already neutral.
    if ($Solve -and $right.Kind -eq 'Meta' -and !$right.Data.Solution -and
        $left.Kind -eq 'App' -and (Get-Head $left) -eq $left) {
        return Resolve-Equation $right $left
    }
    if ($left -ne $right) { Compare-Value (Get-Value $left) (Get-Value $right) $Solve }
}
