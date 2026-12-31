# Visit declarations, not evaluated values. Reduction or proof erasure
# could hide a premise. All instances share their original dependencies.
function Visit-Symbol($symbol) {
    $symbol = $symbol.Origin
    if ($seen.ContainsKey($symbol)) { return }
    $decl = $world[$symbol]
    $seen[$symbol] = $decl
    Visit-Term $decl.Type
    if ($decl['Body']) { Visit-Term $decl.Body }
    if ($decl.Kind -eq 'Family') {
        foreach ($member in $decl.Block) {
            Visit-Symbol $member.Family.Data
            foreach ($ctor in $world[$member.Family.Data].Constructors) { Visit-Symbol $ctor.Ref.Data }
        }
    }
}

function Visit-Term($term) {
    if ($term.Kind -eq 'Const') { Visit-Symbol $term.Data }
    if ($term.Kind -eq 'Elim') { Visit-Symbol $term.Data.Family }
    foreach ($child in $term.Kids) { Visit-Term $child }
}

# Separate walks keep shared premises visible in every part of the proof.
function Add-Dependencies($term, $part) {
    $seen = $uses[$part]
    Visit-Term $term
}

# Instantiate at the challenge's rigid levels, in declaration order.
# An independent proof with no level parameters is also usable.
function Get-Answer($table, $name, $levels) {
    $ref = $table[$name]
    if (!$ref -or !$world[$ref.Data]['Body']) { throw "Missing proof for $name" }
    if ($ref.Data.Levels.Length) { return Get-Instance $ref.Data $levels }
    $ref
}

function Test-Target($name, $target) {
    $proof = Get-Answer $answers $name $target.Levels
    $source = Get-TermType $proof @{}
    if ((Get-Sort $source @{}) -ne 0) { throw "Expected a proof for $name" }

    # Check S -> T and then its application to the submitted proof of S.
    # Identity handles the common case of definitionally equal propositions.
    $h = New-Node Var h
    $arrow = New-Node Pi $h @($source, $target.Type)
    $adapter = if ($Bridge) { Get-Answer $adapters $name $target.Levels }
    else { New-Node Lam $h @($source, $h) }
    $target.Source = $source
    Add-Dependencies $proof Solution
    if ($Bridge) {
        $target.Adapter = $adapter.Data.Origin
        Add-Dependencies $adapter Bridge
    }
    Assert-Equal (Get-TermType $adapter @{}) $arrow
    Assert-Equal (Get-TermType (New-Application $adapter $proof) @{}) $target.Type
}

# One invocation owns one environment. The spec fixes all permitted
# symbols before any candidate declarations enter the environment.
function Get-DTVerdict {
    param(
        [Parameter(Mandatory)] [scriptblock] $Spec,
        [Parameter(Mandatory)] [object] $Solution,
        [string[]] $AllowedAxioms = @(),
        [scriptblock] $Bridge,
        [string[]] $ModulePath = @()
    )

    $world = @{}
    $scope = $definitions = @{}
    $trusted = [hashtable]::new([StringComparer]::Ordinal)
    $targets = [Collections.Specialized.OrderedDictionary]::new([StringComparer]::Ordinal)
    $allowed = @{}
    $uses = [ordered]@{ Spec = @{}; Solution = @{}; Bridge = @{} }
    $stage = 'Spec'
    $status = 'ERROR'
    $reason = $null
    try {
        $units = New-Units $ModulePath
        $null = Read-Program $Spec $world $trusted Spec $targets
        if (!$targets.psbase.Count) { throw 'Expected at least one theorem in Spec' }
        foreach ($name in $targets.psbase.Keys) {
            if ($trusted[$name]) { throw "Target $name already exists in Spec" }
            Add-Dependencies $targets[$name].Type Spec
        }
        foreach ($name in $AllowedAxioms) {
            $ref = $trusted[$name]
            if (!$ref -or $world[$ref.Data].Kind -ne 'Axiom') { throw "Unknown trusted axiom $name" }
            $allowed[$ref.Data] = $true
        }

        $stage = 'Solution'
        $answers = $trusted.Clone()
        if ($Solution -is [scriptblock]) {
            $null = Read-Program $Solution $world $answers Solution
        } elseif ($Solution -is [string] -or $Solution -is [IO.FileInfo]) {
            $file = (Resolve-Path -LiteralPath $Solution).ProviderPath
            $reader = Open-Resource ([IO.File]::ReadAllBytes($file))
            try { Read-Unit $answers } finally { $reader.Dispose() }
        } else { throw 'Expected a script block or assembly path' }
        if ($Bridge) {
            $stage = 'Bridge'
            $adapters = $answers.Clone()
            foreach ($name in $targets.psbase.Keys) { $adapters.Remove($name) }
            $null = Read-Program $Bridge $world $adapters Bridge
        }
        foreach ($name in $targets.psbase.Keys) {
            $stage = "Bridge for $name"
            Test-Target $name $targets[$name]
        }
        $stage = 'Axiom policy'
    } catch {
        $ex = $_.Exception
        if ($stage -ne 'Spec' -and (($stage -eq 'Solution' -and $Solution -isnot [scriptblock]) -or
            $ex -is [IO.InvalidDataException] -or $ex -is [ProofFailure] -or
            ($ex -is [Management.Automation.RuntimeException] -and $ex.WasThrownFromThrowStatement) -or
            $ex -is [ArgumentException])) { $status = 'REJECTED' }
        $reason = $ex.Message -replace '[\r\n]+',' '
    }
    $seen = @{}
    foreach ($group in $uses.Values) {
        foreach ($key in $group.Keys) { $seen[$key] = $group[$key] }
    }
    $ordered = @($seen.Keys | Sort-Object Name -CaseSensitive)
    $axioms = $ordered.Where({ $seen[$_].Kind -eq 'Axiom' })
    if ($stage -eq 'Axiom policy') {
        $denied = $axioms.Where({ !$allowed[$_] })
        if ($denied.Count) {
            $status = 'REJECTED'
            $reason = "Unpermitted axioms  $($denied -join ', ')"
        } else { $status = 'ACCEPTED' }
    }
    Format-Verdict
}

function Format-Verdict {
    $dependencies = foreach ($key in $ordered) {
        if ($seen[$key]['Private']) { "Logic.$key" }
        elseif ($targets.Contains($key.Name) -and $targets[$key.Name]['Adapter'] -eq $key) { "Bridge.$key" }
        else { $key.Name }
    }
    $names = @{ explicit = $true }
    foreach ($key in $ordered) { $names[$key] = $key.Name }
    $lines = @(
        "Verdict  $status"
        if ($reason) { "$stage  $reason" }
        foreach ($name in $targets.psbase.Keys) {
            $target = $targets[$name]
            "Theorem  $name"
            if ($target.Levels.Length) { "Universes  $($target.Levels -join ', ')" }
            "Spec     $($target.Type.Format($names))"
            if ($target['Source']) { "Submitted  $($target.Source.Format($names))" }
        }
        if ($stage -eq 'Axiom policy') {
            'Kernel and bridge  PASS (Submitted -> Spec)'
            if ($status -eq 'ACCEPTED') { 'Axiom policy  PASS' }
        }
        else { 'Verification incomplete. Dependencies may be partial.' }
        if ($allowed.Count) { "Permitted axioms  $($AllowedAxioms -join ', ')" }
        else { 'Permitted axioms  None' }
        "Required axioms   $($axioms.Count)"
        foreach ($axiom in $axioms) {
            $source = if ($seen[$axiom].Standard) { 'Logic' } else { 'user' }
            $parts = $uses.Keys.Where({ $uses[$_].ContainsKey($axiom) })
            "  [$source] $axiom  $($seen[$axiom].Type.Format($names))  (used by $($parts -join ', '))"
        }
        "Declarations  $($dependencies -join ', ')"
        'Trusted computing base (TCB)'
        '  Logic  CIC with impredicative Prop, proof irrelevance, function eta, K and the assumptions above.'
        '  Core.psm1, Universes.ps1  Terms, substitution, universe comparison and instantiation.'
        '  Kernel.ps1, Inductive.ps1  Typing, declaration checks, positivity and structural recursion.'
        '  Evaluation.ps1  Conversion, closures and reduction.'
        $primitives = $ordered.Where({ $seen[$_].Kind -like 'Quot*' })
        if ($primitives.Count) { "  Logic.ps1  Trusted quotient signatures for $($primitives -join ', ')." }
        if ($Solution -isnot [scriptblock] -or $ModulePath.Count) {
            '  Module replay  Modules.ps1, Codec.ps1, PEReader and the built-in libraries used above.'
        }
        '  Spec and policy  Caller, PowerShell parser, PwshDT.psm1, Elaboration.ps1, Tactic.ps1, Meta.ps1 and Verdict.ps1.'
        "  Host  PowerShell $($PSVersionTable.PSVersion), .NET $([Environment]::Version), $($PSVersionTable.OS) and hardware."
    )
    $lines -join [Environment]::NewLine
}
