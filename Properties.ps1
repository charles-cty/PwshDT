using module ./Core.psm1
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'
. "$PSScriptRoot/Universes.ps1"
. "$PSScriptRoot/Evaluation.ps1"
. "$PSScriptRoot/Elaboration.ps1"
. "$PSScriptRoot/Kernel.ps1"
. "$PSScriptRoot/Inductive.ps1"
$scope = @{}
$definitions = @{}

# Independent readback by binding distance. Replace the free X in the
# reference result, even when its replacement shares binder identities.
function Read-Index($term, $bound, $sub = 'X') {
    if ($term.Kind -eq 'Var') {
        $i = [array]::IndexOf($bound, $term)
        if ($i -ge 0) { return "bound$i" }
        if ($term -eq $x) { return $sub }
        return $free[$term]
    }
    if ($term.Kind -eq 'Sort') { return 'Type' }
    $first = Read-Index $term.Kids[0] $bound $sub
    if ($term.Kind -in 'Pi','Lam','Let') { $bound = @($term.Data) + $bound }
    $rest = foreach ($child in ($term.Kids | Select-Object -Skip 1)) {
        Read-Index $child $bound $sub
    }
    "($($term.Kind) $first $rest)"
}

$x, $y, $z, $w = 1..4 | ForEach-Object { New-Node Var x }
$free = @{ ($y) = 'Y'; ($z) = 'Z'; ($w) = 'W' }
$type = New-Node Sort 1L
$arg = New-Application $y $z
$replacement = Read-Index $arg @()
$kinds = 'Pi','Lam','Let'
foreach ($outer in $kinds) {
    foreach ($inner in $kinds) {
        foreach ($domain in $x,$y,$w,$type) {
            foreach ($u in $x,$y,$z,$w,$type) {
                foreach ($v in $x,$y,$z,$w,$type) {
                    $app = New-Application $u $v
                    $b = New-Node $inner $z @($domain, $app)
                    $a = New-Node $outer $y @($x, $b)
                    $term = New-Node Elim $null @($x, $a, $b, $app)
                    $actual = Read-Index ($term.Copy(@{ ($x) = $arg }, $true)) @()
                    $expected = Read-Index $term @() $replacement
                    if ($actual -cne $expected) { throw "$actual differs from $expected" }
                }
            }
        }
    }
}

# The printer must keep nested applications and distinct binders visible.
$call = New-Application $x @($y, (New-Application $y $x))
$nested = New-Node Lam $x @($type, (New-Node Lam $y @($type, $call)))
if ("$nested" -cne '(fn (arg $x : Type) => (fn (arg $x1 : Type) => (& $x $x1 (& $x1 $x))))') {
    throw "Ambiguous function display $nested"
}

# Opening before solving and solving before opening must agree.
$hole = New-Hole @($x)
$lam = New-Node Lam $x @($type, $hole)
$early = $lam.Open($y)
Resolve-Equation $hole $x
if ((Get-Head $early) -ne $y -or $lam.Open($y) -ne $y) { throw 'Lost substitution' }

function Assert-Failure($pattern, $action) {
    try { $null = & $action }
    catch {
        if ($_.Exception.Message -match $pattern) { return }
        throw
    }
    throw "Expected $pattern"
}

foreach ($kind in 'Lam','Pi') {
    $id = New-Node $kind $x @($type, $x)
    Assert-Equal $id (New-Node $kind $y @($type, $y))
    Assert-Failure 'Type mismatch' { Assert-Equal $id (New-Node $kind $y @($type, $x)) }
}
Assert-Failure 'Invalid Core' { Get-TermType $hole @{} }
Assert-Failure 'Invalid Core' { Get-TermType (New-Node Pack $null) @{} }
$left = New-Hole @($x)
$right = New-Hole @($y)
Resolve-Equation $left $right
Assert-Failure 'escapes' { Assert-Equal $right $y -Solve }

# Bypass elaboration to check the admission rules themselves.
$world = @{}
$bad = [Symbol]::new('bad', @())
Assert-Failure 'Type mismatch' { Add-Definition $bad $type $type }
Assert-Failure 'Unknown constant' { Add-Definition $bad (New-Node Const $bad) }
Assert-Failure 'Free universe' { Add-Definition $bad (New-Node Lam $x @((New-Node Sort (New-Level param u)), $x)) }
if ($world.Count) { throw 'Rejected definition entered the environment' }

$family = New-Family N $type 0
$ctors = @(
    @{ Name = 'Z'; Type = $family }
    @{ Name = 'Bad'; Type = $type }
)
Assert-Failure 'strictly positive' { Complete-Block @(@{ Family = $family; Constructors = $ctors }) }
if ($world.Count -ne 1) { throw 'A failed block exposed a constructor' }
Assert-Failure 'Cannot eliminate' { Get-Elimination $family }

# Undo a link that changed depth, universe and permitted locals.
$trail = [Collections.Generic.Stack[object]]::new()
$a = New-Hole @($x)
$a.Data.Small = $true
$b = New-Hole @($y) $true 2
Resolve-Equation $a $b
$checkpoint = $trail.Count
$bindings = @{}
Add-Binding $bindings $x $a
Undo-Search $checkpoint
if (!$a.Data.Solution -or $bindings.Count) { throw 'Wrong checkpoint' }
Undo-Search 0
if ($a.Data.Solution -or $b.Data.Solution -or $b.Data.Depth -ne 2 -or $b.Data.Small) {
    throw 'A failed branch constrained a shared hole'
}
Resolve-Equation $b $y
