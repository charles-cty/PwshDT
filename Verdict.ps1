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

function Get-Verdict($symbol) {
    $seen = @{}
    Visit-Symbol $symbol
    $decl = $seen[$symbol]
    $status = switch ($decl.Kind) {
        Axiom { 'ASSUMED' }
        { $_ -in 'Opaque','Def' } {
            if ((Get-Sort $decl.Type @{}) -eq 0) { 'PROVED' } else { 'CHECKED' }
        }
        { $_ -in 'Family','Ctor' } { 'CHECKED' }
        default { 'PRIMITIVE' }
    }
    $ordered = @($seen.Keys | Sort-Object Name -CaseSensitive)
    $dependencies = foreach ($key in $ordered) {
        if ($seen[$key]['Private']) { "Logic.$key" } else { $key.Name }
    }
    $axioms = $ordered.Where({ $seen[$_].Kind -eq 'Axiom' })
    $primitives = $ordered.Where({ $seen[$_].Kind -like 'Quot*' })
    # Reserve global names when printing binders and retain universe instances.
    $names = @{ explicit = $true }
    foreach ($key in $ordered) { $names[$key] = $key.Name }
    $lines = @(
        "Verdict  $status  $symbol  [$($decl.Kind)]"
        if ($symbol.Levels.Length) { "Universes  $($symbol.Levels -join ', ')" }
        "Spec     $($decl.Type.Format($names))"
        if ($decl['Body'] -and $decl.Noncomputable) { 'Marked noncomputable' }
        "Axioms   $($axioms.Count)"
        if ($axioms.Count) { '  Validity depends on the following assumptions.' }
        foreach ($axiom in $axioms) {
            $source = if ($seen[$axiom]['Standard']) { 'Logic' } else { 'user' }
            "  [$source] $axiom  $($seen[$axiom].Type.Format($names))"
        }
        "Declarations  $($dependencies -join ', ')"
        'Trusted computing base (TCB)'
        '  Logic  CIC with impredicative Prop, proof irrelevance, function eta, K and the assumptions above.'
        '  Core.psm1, Universes.ps1  Terms, substitution, universe comparison and instantiation.'
        '  Kernel.ps1, Inductive.ps1  Typing, declaration checks, positivity and structural recursion.'
        '  Evaluation.ps1  Conversion, closures and reduction.'
        if ($primitives.Count) { "  Logic.ps1  Trusted quotient signatures for $($primitives -join ', ')." }
        '  Source and report  PowerShell parser, PwshDT.psm1, Elaboration.ps1 and Verdict.ps1.'
        "  Host  PowerShell $($PSVersionTable.PSVersion), .NET $([Environment]::Version), $($PSVersionTable.OS) and hardware."
        '  Execution only  Erasure, Emit.psm1, Reflection.Emit and the JIT for generated IL.'
    )
    $lines -join [Environment]::NewLine
}
