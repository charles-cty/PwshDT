# Quotation reads syntax. Only an explicit extension or continuation
# runs host code. The callback must return one term or one computation.
class Tactic {
    [string] $Source
    [object[]] $Steps
    Tactic([object[]] $steps) { $this.Steps = $steps }
}

function Add-Tactic($name, $value) {
    Assert-Name $name
    if ($tactics.ContainsKey($name) -or $name -cin 'intro','intros','assumption','constructor','rfl','fail',
        'refine','exact','apply','cases','induction','splice','lazymatch','multimatch','choose','first',
        'once','attempt','repeat','progress','focus','solve','all_goals') { throw "Duplicate tactic $name" }
    $tactics.Add($name, $value)
}

function New-Registry($libraries) {
    $tactics = [hashtable]::new([StringComparer]::Ordinal)
    foreach ($library in $libraries) {
        foreach ($key in $library.psbase.Keys) { Add-Tactic $key $library[$key] }
    }
    $tactics
}

function Read-Quotation($block, $globals = $null) {
    $quote = [Tactic]::new(@(Read-Steps $block))
    # Capture the module namespace. A local introduced inside the
    # quotation can still shadow a declaration of the same name.
    if ($null -ne $globals) {
        $quote.Steps = @(@{ Op = 'Bind'; Values = $globals; Steps = $quote.Steps; Global = $true })
    }
    $quote.Source = $block.Extent.Text
    if ($block.Parent -is [ScriptBlockExpressionAst]) {
        $quote.Source = $quote.Source.Substring(1, $quote.Source.Length - 2)
    }
    $quote
}

function New-DTTactic([scriptblock] $Script, [hashtable] $Bindings = @{}, [scriptblock] $Then) {
    if (!$Bindings.psbase.Count -and !$Then) { return Read-Quotation $Script.Ast }
    $steps = @(Read-Steps $Script.Ast)
    if ($Bindings.psbase.Count) {
        foreach ($term in $Bindings.psbase.Values) {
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
    # Cache the runtime value of a closed declaration in this program.
    # A function gives the host a reusable delegate, never a proof.
    $context | Add-Member ScriptMethod Compute {
        param([string] $name)
        $ref = $this.Locals[$name]
        if (!$ref -or $ref.Kind -ne 'Const') { throw "Expected a closed declaration for $name" }
        $computed[$ref.Data] ??= Invoke-Core @((New-RuntimeEntry $ref)) $world
        $computed[$ref.Data]
    }
    $context | Add-Member ScriptMethod Exact { param([Term] $term) $term }
    $context | Add-Member ScriptMethod Fail { param($message) [ProofFailure]::new($message) }
    $context
}

function Invoke-Extension($extension, $arguments) {
    if (!$extension -or ($extension -is [scriptblock] -and $mode -notin 'Program','Module')) { throw "Unknown tactic $op" }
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

# A capture may refer to outer locals but cannot export an opened binder.
function Test-Dependency($term, $bound) {
    if ($term -in $bound) { return $true }
    foreach ($kid in $term.Kids) { if (Test-Dependency $kid $bound) { return $true } }
    $false
}

function Test-Pattern($pattern, $value, $bindings, $bound = @()) {
    if ($pattern.Kind -eq 'Hole') { return $true }
    if ($pattern.Kind -eq 'Capture') {
        $known = $bindings[$pattern.Data]
        if ($known) { return Test-Conversion (Get-Value $known) (Get-Value $value) }
        if ($bound.Count -and (Test-Dependency $value $bound)) { return $false }
        $bindings[$pattern.Data] = $value
        return $true
    }
    $value = Get-Head $value
    if ($pattern.Kind -eq 'Poly') {
        return $value.Kind -eq 'Const' -and $value.Data.Origin -eq $pattern.Data
    }
    if ($pattern.Kind -notin 'App','Pi') { return Test-Conversion (Get-Value $pattern) (Get-Value $value) }
    if ($pattern.Kind -ne $value.Kind -or !(Test-Pattern $pattern.Kids[0] $value.Kids[0] $bindings $bound)) {
        return $false
    }
    if ($pattern.Kind -eq 'App') { return Test-Pattern $pattern.Kids[1] $value.Kids[1] $bindings $bound }
    $x = $value.Data
    $scope = Add-Local $scope $x $value.Kids[0]
    Test-Pattern ($pattern.Open($x)) $value.Kids[1] $bindings ($bound + $x)
}

function Read-Rules {
    if ($n -ne 2 -or $words[1].Extent.Text -cne 'goal' -or $words[2] -isnot [ScriptBlockExpressionAst]) {
        throw "Expected $op goal and a block"
    }
    $readingPattern = $true
    foreach ($row in @(Read-Commands $words[2].ScriptBlock)) {
        if ($row.Count -lt 5 -or $row[0].Extent.Text -cne 'case' -or $row[-4].Extent.Text -cne 'proves' -or
            $row[-2].Extent.Text -cne '=>' -or $row[-1] -isnot [ScriptBlockExpressionAst]) {
            throw 'Expected case hypotheses proves target => block'
        }
        $bindings = [hashtable]::new([StringComparer]::Ordinal)
        if (!(Test-Pattern (Read-Expression $row[-3] $names) $target $bindings)) { continue }
        $tests = @(for ($i = 1; $i -lt $row.Count - 4; $i++) {
            if ($row[$i] -isnot [ParenExpressionAst]) { throw 'Expected (name pattern)' }
            $pair = Read-Words $row[$i].Pipeline
            if ($pair.Count -ne 2) { throw 'Expected (name pattern)' }
            Assert-Name $pair[0].Extent.Text
            @{ Name = $pair[0].Extent.Text; Pattern = Read-Expression $pair[1] $names }
        })
        $body = @(Read-Steps $row[-1].ScriptBlock)
        if ($op -eq 'lazymatch') { $body = @(@{ Op = 'Cut'; Depth = $choices.Count }) + $body }
        $rule = @{ Op = 'Call'; Words = $words; Tests = $tests; Body = $body; Values = $bindings; Used = @() }
        @{ Steps = @($rule) }
    }
}

function Select-Hypothesis {
    $i = $step.Used.Count
    if ($i -eq $step.Tests.Count) {
        $state.Work = @(@{ Op = 'Bind'; Values = $step.Values; Steps = $step.Body }) + $state.Work
        return
    }
    $test = $step.Tests[$i]
    $branches = @(foreach ($hyp in Get-Hypotheses $scope) {
        if ($hyp.Variable -in $step.Used) { continue }
        $next = $step.Clone()
        $next.Values = $step.Values.Clone()
        if (Test-Pattern $test.Pattern $hyp.Type $next.Values) {
            $next.Values.Add($test.Name, $hyp.Variable)
            $next.Used += $hyp.Variable
            @{ Steps = @($next) }
        }
    })
    Start-Choice $branches
}
