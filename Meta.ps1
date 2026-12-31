# Quotation reads syntax. Only an explicit extension or continuation
# runs host code. The callback must return one term or one computation.
class Tactic {
    [object[]] $Steps
    Tactic([object[]] $steps) { $this.Steps = $steps }
}

function New-DTTactic([scriptblock] $Script, [hashtable] $Bindings = @{}, [scriptblock] $Then) {
    $steps = @(Read-Steps $Script.Ast)
    if ($Bindings.Count) {
        foreach ($term in $Bindings.Values) {
            if ($term -isnot [Term]) { throw 'Expected DT terms as bindings' }
        }
        $steps = @(@{ Op = 'Bind'; Values = $Bindings.Clone(); Steps = $steps })
    }
    if ($Then) { $steps += @{ Op = 'Then'; Run = $Then } }
    [Tactic]::new($steps)
}

function Get-Hypotheses($scope) {
    $locals = @($scope.Keys)
    [array]::Reverse($locals)
    foreach ($x in $locals) { @{ Variable = $x; Type = $scope[$x] } }
}

function New-Context {
    $context = [pscustomobject]@{
        Target = $target
        Locals = $names
        Hypotheses = @(Get-Hypotheses $scope)
    }
    $context | Add-Member ScriptMethod Whnf { param($term) Get-Head $term }
    $context | Add-Member ScriptMethod InferType { param($term) Get-TermType $term $scope }
    $context | Add-Member ScriptMethod IsDefEq {
        param($left, $right)
        Test-Conversion (Get-Value $left) (Get-Value $right)
    }
    $context | Add-Member ScriptMethod Exact { param([Term] $term) $term }
    $context | Add-Member ScriptMethod Fail { param($message) [ProofFailure]::new($message) }
    $context
}

function Invoke-Extension($extension, $arguments) {
    if ($mode -ne 'Program' -or !$extension) { throw "Unknown tactic $op" }
    $result = if ($extension -is [scriptblock]) {
        & $extension (New-Context) @arguments
    } else { $extension }
    Add-Computation $result
}

function Add-Computation($result) {
    if ($result -is [ProofFailure]) { throw $result }
    if ($result -is [Tactic]) { $state.Work = $result.Steps + $state.Work }
    elseif ($result -is [Term]) {
        $call = @{ Op = 'Call'; Action = 'exact'; Words = @(@{ Extent = $site.Current }, $result) }
        $state.Work = @($call) + $state.Work
    } else { throw 'Expected one tactic or proof term' }
}
