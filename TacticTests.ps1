Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

Invoke-DT {
    type P : Prop = { A : P }
    type Q : Prop = { B : Q }
    let identity = { intro x; exact x }
    let annotated = { intro (x P); exact x }
    let retry : (arr P Q P) = {
        choose { intro x; intro h } { intro h; intro x }
        exact h
    }
    let nested : (arr P P) = {
        choose { once { choose { fail } { intro x } }; fail } { intro h }
        solve { exact h }
    }
    let steps : (arr P P) = {
        & try { intro; fail }
        repeat { intro x }
        repeat { & try { fail } }
        focus { exact x }
    }
}
Assert-Rejected 'Type mismatch' {
    let committed (P Prop) (Q Prop) : (arr P Q P) = {
        first { intro x; intro h } { intro h; intro x }
        exact h
    }
}
Assert-Rejected 'Unknown tactic' { let bad : Prop = { first { typo } { exact Prop } } }
Assert-Rejected 'Unsolved goal' { let bad (P Prop) : (arr P P) = { intro h } }
Assert-Rejected 'No progress' { let bad : Prop = { progress { & try { fail } } } }
