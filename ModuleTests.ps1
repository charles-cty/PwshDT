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
} finally {
    [IO.Directory]::Delete($dir, $true)
}
