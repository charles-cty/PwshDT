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
        attempt { intro; fail }
        repeat { intro x }
        repeat { attempt { fail } }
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
Assert-Rejected 'No progress' { let bad : Prop = { progress { attempt { fail } } } }

Invoke-DT {
    type Both (P Prop) (Q Prop) : Prop = { Pair (x P) (y Q) : (Both P Q) }
    let mp (P Prop) (Q Prop) : (arr (arr P Q) P Q) = { intros f x; apply f; assumption }
    let pair (P Prop) (Q Prop) : (arr P Q (Both P Q)) = {
        intros
        constructor
        all_goals { assumption }
    }
    let pair2 (P Prop) (Q Prop) (x P) (y Q) : (Both P Q) = {
        refine (Pair _ _ _ _)
        exact x
        exact y
    }
    let fst (P Prop) (Q Prop) (p (Both P Q)) : P = {
        cases p { Pair a b => { exact a } }
    }
    let snd (P Prop) (Q Prop) (p (Both P Q)) : Q = { cases p; intros; assumption }
    let retry2 (P Prop) (Q Prop) (R Prop) (f (arr P R)) (g (arr Q R)) (x Q) : R = {
        choose { apply f } { apply g }
        assumption
    }

    type N : Type = { Z : N; S (n N) : N }
    type E (x N) : (arr N Prop) = { Refl : (E x x) }
    let rec add n m = (match n { Z => m; S k => (S (add k m)) })
    let lift (x N) (y N) (h (E x y)) : (E (S x) (S y)) = { cases h { Refl => { rfl } } }
    let plusZero (n N) : (E (add n Z) n) = {
        induction n {
            Z => { rfl }
            S k ih => { apply lift; assumption }
        }
    }
}
Assert-Rejected 'No alternatives|Type mismatch' {
    let bad (P Prop) (Q Prop) (R Prop) (f (arr P R)) (g (arr Q R)) (x Q) : R = {
        first { apply f } { apply g }
        assumption
    }
}
Invoke-DT {
    type N : Type = { Z : N; S (n N) : N }
    type Flag : (arr N Prop) = { Yes : (Flag Z); No : (Flag (S Z)) }
    let flag : (Flag (S Z)) = { constructor }
    let id (P Prop) : (arr P P) = {
        refine (fn x => _)
        repeat { refine _ }
        first { exact _ } { exact x }
    }
}

$extensions = @{
    finish = New-DTTactic { first { assumption } { rfl } }
    direct = New-DTTactic { intro x } -Then { param($x) $x }
    remember = New-DTTactic { intro x } -Then {
        param($x)
        New-DTTactic { intro x; exact saved } -Bindings @{ saved = $x }
    }
    autoProof = {
        param($context)
        if ($context.Whnf($context.Target).Kind -eq 'Pi') {
            return New-DTTactic { intro; autoProof }
        }
        foreach ($h in $context.Hypotheses) {
            $type = $context.InferType($h.Variable)
            if ($context.IsDefEq($type, $context.Target)) { return $context.Exact($h.Variable) }
        }
        $context.Fail('No evidence')
    }
}
Invoke-DT -Tactics $extensions {
    let trivial (P Prop) : (arr P P) = { intro h; splice finish }
    let directId (P Prop) : (arr P P) = { direct }
    let capture (P Prop) (Q Prop) : (arr P Q P) = { remember }
    let staged (P Prop) (Q Prop) : (arr P Q P) = { autoProof }
    type P : Prop = { A : P }
    let fallback : P = { first { autoProof } { exact A } }
}
Assert-Rejected 'Unknown tactic' { let bad : Prop = { autoProof } }

Invoke-DT {
    let useBoth (P Prop) (Q Prop) (f (arr P Q)) (x P) : Q = {
        match goal { case (k (arr ?A ?B)) (v ?A) proves ?B => { exact (k v) } }
    }
    let pick (P Prop) (Q Prop) (R Prop) (f (arr P R)) (g (arr Q R)) (x P) : R = {
        match goal { case (k (arr _ ?B)) proves ?B => { apply k; assumption } }
    }
    let retry (P Prop) (Q Prop) (R Prop) (f (arr P R)) (g (arr Q R)) (x P) : R = {
        multimatch goal { case (k (arr _ ?B)) proves ?B => { apply k } }
        assumption
    }
    let lazy (P Prop) : (arr P P) = {
        lazymatch goal { case proves (arr ?A ?A) => { intro; assumption } }
    }
}
Assert-Rejected 'Type mismatch' {
    let bad (P Prop) (Q Prop) (R Prop) (f (arr P R)) (g (arr Q R)) (x P) : R = {
        lazymatch goal { case (k (arr _ ?B)) proves ?B => { apply k; assumption } }
    }
}

$compute = {
    param($ctx)
    $f = $ctx.Compute('inc')
    if (![object]::ReferenceEquals($f, $ctx.Compute('inc'))) { throw 'Recompiled inc' }
    $v = $f.Invoke($ctx.Compute('Z'))
    $ctx.Exact($ctx.Locals[$v.Name])
}
Invoke-DT -Tactics @{ compute = $compute } {
    type N : Type = { Z : N; S (n N) : N }
    let inc (x N) = (S x)
    let selected : (arr N N) = { compute }
}

Invoke-DT {
    universe u
    type Equal (A (Sort u)) (x A) : (arr A Prop) = { Same : (Equal A x x) }
    let refl (P Prop) : (Equal Prop P P) = { apply Same }
    let stop (P Prop) (f (arr P P)) (h P) : P = {
        repeat { apply f }
        first { exact (f _) } { exact h }
    }
}

Invoke-DT {
    tactic finish { intros; first { assumption } { rfl } }
    tactic introduce { intro }
    let localTactic (P Prop) : (arr P P) = { introduce; finish }
}

Invoke-DT -Tactics @{ openGoal = New-DTTactic { intro } }, @{ closeGoal = New-DTTactic { assumption } } {
    let composed (P Prop) : (arr P P) = { openGoal; closeGoal }
}
Assert-Rejected 'Duplicate tactic' { tactic intro { fail } }
Assert-Rejected 'Duplicate tactic' { tactic foo { fail }; tactic foo { rfl } }
Assert-Rejected 'Unsupported command' { let bad : Prop = { & try { fail } } }
