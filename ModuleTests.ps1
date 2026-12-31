Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'
$dir = [IO.Directory]::CreateTempSubdirectory().FullName
try {
    $base = Join-Path $dir Arithmetic.dll
    $lib = Join-Path $dir Double.dll
    $quote = New-DTTactic { intros; assumption }
    $null = Export-DTModule Arithmetic $base -Tactics @{ trivial = $quote } {
        type N : Type = { Z : N; S (n N) : N }
        let rec add n m = (match n { Z => m; S k => (S (add k m)) })
        let identity x = x
        tactic finish { trivial }
        let helper (P Prop) : (arr P P) = { finish }
    }
    $null = Export-DTModule Double $lib -ModulePath $dir {
        use Arithmetic
        let twice (n N) = (add n n)
        let plusTwo = (add 2)
        let example (P Prop) : (arr P P) = { finish }
    }

    # Start with no dynamic types or delegates from the exporter.
    $child = {
        param($root, $dir)
        $ErrorActionPreference = 'Stop'
        Import-Module (Join-Path $root PwshDT.psm1)
        $results = Invoke-DT -ModulePath $dir {
            use Arithmetic
            use Double
            use Arithmetic
            let proof (P Prop) : (arr P P) = { finish }
            let increase (n N) = (plusTwo (twice n))
            run (increase 1)
            run (match (twice 2) N { Z => Z; S k => k })
            run (identity (add 1 1))
            run twice
        }
        if ($results[-1].Method.DeclaringType.Assembly.GetName().Name -cne 'Double') { throw 'Recompiled twice' }
        $results[0..2] -join ' '
    }
    $out = & (Join-Path $PSHOME pwsh) -NoProfile -CommandWithArgs $child.ToString() $PSScriptRoot $dir
    if ($LASTEXITCODE -or $out -cne '(S (S (S (S Z)))) (S (S (S Z))) (S (S Z))') { throw "Cross-process import failed $out" }

    function Assert-Report($status, $report) {
        if ($report -cnotmatch "^Verdict  $status\b") { throw $report }
    }
    $spec = { theorem helper (P Prop) : (arr P P) }
    Assert-Report ACCEPTED (Get-DTVerdict $spec $lib)
    $stronger = { theorem helper (P Prop) (Q Prop) : (arr P Q P) }
    Assert-Report REJECTED (Get-DTVerdict $stronger $base)
    $bridge = {
        let helper (h (pi (P Prop) (arr P P))) (P Prop) (Q Prop) (p P) (q Q) : P = (h P p)
    }
    Assert-Report ACCEPTED (Get-DTVerdict $stronger $base -Bridge $bridge)

    # A compiled proof must check without loading the generator or its assembly.
    $answer = Join-Path $dir Answer.dll
    $null = Export-DTModule Answer $answer -Tactics @{ host = { New-DTTactic { intros; assumption } } } {
        opaque helper (P Prop) : (arr P P) = { host }
    }
    Assert-Report ACCEPTED (Get-DTVerdict $spec $answer)
    if ([AppDomain]::CurrentDomain.GetAssemblies().GetName().Name -ccontains 'Answer') {
        throw 'Verdict loaded executable code'
    }

    $null = Export-DTModule Answer $answer {
        axiom assume (P Prop) : P
        opaque helper (P Prop) (h P) : P = (assume P)
    }
    $report = Get-DTVerdict $spec $answer
    Assert-Report REJECTED $report
    if ($report -notmatch 'Unpermitted axioms  assume') { throw $report }
    Assert-Report REJECTED (Get-DTVerdict {
        axiom assume (P Prop) : P
        theorem helper (P Prop) : (arr P P)
    } $answer -AllowedAxioms assume)

    $null = Export-DTModule Arithmetic $base { axiom fake : Prop }
    Assert-Report REJECTED (Get-DTVerdict $spec $lib)
    [IO.File]::WriteAllBytes($base, [byte[]](0,1,2))
    Assert-Report REJECTED (Get-DTVerdict $spec $base)
} finally {
    [IO.Directory]::Delete($dir, $true)
}
