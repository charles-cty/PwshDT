#requires -Version 7.5
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'
Import-Module (Join-Path $PSScriptRoot 'PwshDT.psm1')

# Each block starts with an empty environment. The first argument of Eq
# is a type, the second is a parameter, and the third is an index.
$results = Invoke-DT {
    type Nat : Type = { Z : Nat; S (n Nat) : Nat }
    type Eq (A Type) (x A) : (arr A Prop) = { Refl : (Eq A x x) }
    let id : (pi (A Type) (arr A A)) = { intro T; intro x; exact x }
    let inc x = (S x)
    # Inferred type parameters are fresh at each use of a top-level let.
    let identity x = x
    let twice f x = (f (f x))
    let compose f g x = (f (g x))
    let two = (twice inc Z)

    # Fold supplies the result for each recursive field after all fields.
    let add (x Nat) (y Nat) : Nat = (fold x {
        Z => y
        S n ih => (S ih)
    })
    let three = (add two (S Z))
    let arithmetic : (Eq Nat three (S (S (S Z)))) = { rfl }
    let pred (x Nat) = (match x Nat { Z => Z; S n => n })

    # Prove add n Z = n by induction. The step lifts equality through S.
    let lift (x Nat) (y Nat) (e (Eq Nat x y)) : (Eq Nat (S x) (S y)) = (
        match e (returns z p => (Eq Nat (S x) (S z))) { Refl => (Refl Nat (S x)) }
    )
    let addZero (n Nat) : (Eq Nat (add n Z) n) = (fold n (returns k => (Eq Nat (add k Z) k)) {
        Z => (Refl Nat Z)
        S k ih => (lift (add k Z) k ih)
    })

    # Transport a value by matching on a proof of equality.
    let cast (x Nat) (y Nat) (e (Eq Nat x y)) (P (arr Nat Type)) (v (P x)) : (P y) = (
        match e (returns z p => (P z)) { Refl => v }
    )

    type Vec (A Type) : (arr Nat Type) = {
        Nil : (Vec A Z)
        Cons (n Nat) (x A) (xs (Vec A n)) : (Vec A (S n))
    }
    let singleton (x Nat) : (Vec Nat (S Z)) = (Cons _ _ x (Nil Nat))
    let copy (A Type) (n Nat) (xs (Vec A n)) : (Vec A n) = (fold xs (returns i v => (Vec A i)) {
        Nil => (Nil A)
        Cons m x tail ih => (Cons A m x ih)
    })
    let one = (S Z)
    let same : (Eq Nat (pred two) one) = { rfl }
    let xs = (cast (pred two) one same (Vec Nat) (singleton two))
    let ys = (copy Nat one xs)
    let copied : (Eq (Vec Nat one) ys xs) = { rfl }

    type Tree : Type = { Leaf : Tree; Fork (l Tree) (r Tree) : Tree }
    let size (t Tree) : Nat = (fold t {
        Leaf => one
        Fork l r left right => (add left right)
    })
    type Empty : Prop = {}
    let absurd (A Type) (e Empty) : A = (match e {})

    check Prop
    check Type
    check (Type 2)
    check (pi (P Prop) (arr P P))
    check (id _ ys)
    check (addZero two)
    run (identity three)
    run (identity ys)
    run (compose identity inc Z)
    run (size (Fork Leaf (Fork Leaf Leaf)))
    run (let f = (add two) in (f two))
    run (twice (fn n => (pred n)) three)
    run (let x = Z in (let x = (inc x) in x))
}

$expected = @(
    'Type', '(Type 1)', '(Type 3)', 'Prop', '((Vec Nat) one)'
    '(((Eq Nat) ((add two) Z)) two)', '(S (S (S Z)))', '(Cons Z (S (S Z)) Nil)', '(S Z)', '(S (S (S Z)))'
    '(S (S (S (S Z))))', '(S Z)', '(S Z)'
)
if ($results.Count -ne $expected.Count) { throw "Unexpected output count $($results.Count)" }
for ($i = 0; $i -lt $expected.Count; $i++) {
    if ($results[$i].ToString() -cne $expected[$i]) { throw "Result $i was $($results[$i])" }
}

function Assert-Rejected($reason, $program) {
    try { $null = Invoke-DT $program }
    catch {
        if ($_.Exception.Message -notmatch $reason) { throw }
        return
    }
    throw "Accepted invalid program $program"
}

Assert-Rejected 'Type mismatch' { let paradox : Type = Type }
Assert-Rejected 'Type mismatch' { let paradox : Prop = Prop }
Assert-Rejected 'Expected a type' { type T : Type = { C : T }; let bogus : C = C }
Assert-Rejected 'Occurs check' { let omega x = (x x) }
Assert-Rejected 'escapes its scope' { let leak x (A Type) (f (arr A A)) = (f x) }
Assert-Rejected 'Unknown name' { let loop (x Type) : Type = (loop x) }
Assert-Rejected 'Unknown name' { type False : Prop = {}; let lie : False = lie }
Assert-Rejected 'Unsolved hole' { type False : Prop = {}; let lie : False = _ }
Assert-Rejected 'strictly positive' { type Bad : Type = { Roll (f (arr Bad Prop)) : Bad } }
Assert-Rejected 'strictly positive' {
    let Neg (A Type) = (arr A A)
    type Bad : Type = { Roll (f (Neg Bad)) : Bad }
}
Assert-Rejected 'exceeds the universe' { type Small : Type = { Pack (A Type) : Small } }
Assert-Rejected 'Nonuniform' {
    type T (A Type) : Type = { Make (B Prop) : (T Prop) }
}
Assert-Rejected 'in an index' { type T : (arr Type Type) = { C : (T (T Prop)) } }
Assert-Rejected 'Cannot eliminate' {
    type Or : Prop = { L : Or; R : Or }
    let choose (e Or) : Type = (match e { L => Prop; R => Prop })
}
Assert-Rejected 'Incomplete branches' {
    type T : Type = { A : T; B : T }
    let bad (x T) : T = (match x { A => A })
}
Assert-Rejected 'Expected branch' {
    type T : Type = { A : T; B : T }
    let bad (x T) : T = (match x { A => A; A => A })
}
Assert-Rejected 'Type mismatch' {
    type Nat : Type = { Z : Nat; S (n Nat) : Nat }
    type Eq (A Type) (x A) : (arr A Prop) = { Refl : (Eq A x x) }
    let lie : (Eq Nat Z (S Z)) = { rfl }
}
Assert-Rejected 'Unsupported syntax' { run $(throw 'executed') }
'All tests passed'
