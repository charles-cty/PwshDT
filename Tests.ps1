#requires -Version 7.5
[CmdletBinding()]
param()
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

    # Conversion under binders covers proof arguments, dependent eta and K.
    let irr (Q Prop) (p Q) (q Q) (g (arr Q Prop)) : (Eq Prop (g p) (g q)) = { rfl }
    let eta (B (arr Nat Type)) (f (pi (n Nat) (B n))) : (Eq (pi (n Nat) (B n)) f (fn n => (f n))) = { rfl }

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

    let k (x Nat) (p (Eq Nat x x)) : (Eq Nat (cast x x p (fn n => Nat) x) x) = { rfl }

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
Assert-Rejected 'Type mismatch' {
    type N : Type = { Z : N; S (n N) : N }
    type E (x N) : (arr N Prop) = { Refl : (E x x) }
    let bad (x N) (y N) (p (E x y)) : (E (match p N { Refl => Z }) Z) = { rfl }
}
Assert-Rejected 'Unsupported syntax' { run $(throw 'executed') }

& "$PSScriptRoot/Properties.ps1"

# Keep the two sorts distinct. Girard's self-instantiation needs a
# universe closed over itself. Its Prop analogue is legal and harmless.
Assert-Rejected 'Type mismatch' {
    let D = (pi (X Type) (arr X X))
    let delta (x D) = (x D x)
}
Assert-Rejected 'Type mismatch' {
    # Hurkens' encoding needs a small universe with a large product.
    let forallLarge (P (arr Type Type)) : Type = (pi (X Type) (P X))
}
Assert-Rejected 'Type mismatch' {
    let U = (Type 1)
    let decode (x U) = x
    let self : U = (decode U)
}
Assert-Rejected 'strictly positive' {
    type False : Prop = {}
    type D : Type = { Roll (neg (let A = D in (arr A False))) : D }
}
Assert-Rejected 'strictly positive' {
    type False : Prop = {}
    type D : Prop = { Mk (f (arr (arr D False) False)) : D }
}
Assert-Rejected 'Cannot eliminate' {
    type Exists (P (arr Type Prop)) : Prop = { Ex (A Type) (p (P A)) : (Exists P) }
    let witness (P (arr Type Prop)) (x (Exists P)) : Type = (match x { Ex A p => A })
}
Assert-Rejected 'Unknown name loop' {
    type N : Type = { Z : N; S (x N) : N }
    let loop (x N) : N = (fold x { Z => Z; S k ih => (loop x) })
}
Assert-Rejected 'escapes its scope' {
    type T : Type = { A : T; B : T }
    type Eq (A Type) (x A) : (arr A Prop) = { Refl : (Eq A x x) }
    let use (z T) (e (Eq T z z)) = e
    let bad = (let f = (fn (x T) (y T) => (Refl T _)) in (fn (b T) => (use b (f A B))))
}
Assert-Rejected 'Type mismatch' {
    type N : Type = { Z : N }
    let bad (x N) = (match x (returns (k Type) => N) { Z => Z })
}
Assert-Rejected 'Use check' { run Type }
Assert-Rejected 'Use check' { type P : Prop = { Proof : P }; run Proof }
Assert-Rejected 'Tests.ps1:\d+:\d+.*Unknown name' { run (missing Z) }

$more = Invoke-DT {
    type N : Type = { Z : N; S (x N) : N }
    type P : Prop = { H : P }
    type Same (x N) : (arr N Prop) = { Here : (Same x x) }
    let refl : (Same Z Z) = { rfl }
    let D = (pi (X Prop) (arr X X))
    let self (x D) = (x D x)
    let id x = x
    let k (A Type) (B Type) (x A) (y B) = x
    let outer (B Type) = (k B)
    check outer
    let alias = id
    check (alias H)
    check (alias Type)
    check (arr (Type 2147483647) Type)
    check (arr Type (Type 2147483647))
    run (id (fn (x N) => x) Z)
    run (let A = N in (let f = (fn (x A) => x) in (f Z)))

    type List (A Type) : Type = { Nil : (List A); Cons (h A) (t (List A)) : (List A) }
    type Prod (A Type) (B Type) : Type = { Pair (x A) (y B) : (Prod A B) }
    let add (x N) (y N) : N = (fold x { S k ih => (S ih); Z => y })
    let mul (x N) (y N) : N = (fold x { Z => Z; S k ih => (add y ih) })
    let neg (x N) = (match x N { S k => k; Z => Z })
    let f (x N) = ($x + 2 * $x)
    run (f 1)
    run (& (fn (x N) => (-$x)) 1)
    run (Z | S | add 1)
    run (0,1)
    run @(0,1)

    # Lower the same polymorphic function at a proposition and at data.
    type Box : Type = { Mk (p P) (n N) : Box }
    let box (x N) : Box = (let p = (id H) in (Mk p (id x)))
    let project (b Box) : N = (match b { Mk h n => n })
    run (box Z)
    run (project (box (S Z)))

    # Only the inner branch needs y. The enclosing lambda must pass it on.
    let delayed (x N) = (let y = (S x) in (fn (n N) => (match n (returns (k N) => N) {
        Z => y
        S j => j
    })))
    run (delayed 1 Z)
    let const (x N) (unused N) (y N) = x
    let shared = (const Z Z)
    run shared
    run shared
    run (fn (x N) => x)
}

$expected = @(
    "(pi (B Type) (pi (B' Type) (pi (x B) (pi (y B') B))))"
    'P', '(Type 1)', '(Type 2147483648)', '(Type 2147483648)', 'Z', 'Z'
    '(S (S (S Z)))', 'Z', '(S (S Z))', '(Pair Z (S Z))', '(Cons Z (Cons (S Z) Nil))'
    '(Mk Z)', '(S Z)', '(S (S Z))'
)
for ($i = 0; $i -lt $expected.Count; $i++) {
    if ($more[$i].ToString() -cne $expected[$i]) { throw "Result $i was $($more[$i])" }
}
if (![object]::ReferenceEquals($more[-3], $more[-2])) { throw 'Repeated global allocation' }
if ($more[-1].Method.DeclaringType -ne $more[-2].Method.DeclaringType) { throw 'Separate assemblies' }
if ($more[-2].Target.Length -ne 1 -or $null -ne $more[-1].Target) { throw 'Unexpected captures' }

# Compare the same checked term under NbE and the JIT. Reconstruct
# the fields from the declaration, independently of the IL slot map.
& (Get-Module PwshDT) {
    $world = @{}
    $scope = $definitions = @{}
    function Assert-Data($value, $runtime) {
        $app = Get-Spine $value
        $ctor = $world[$app.Head.Data]
        if ($ctor.Tag -ne $runtime.Tag -or $app.Head.Data.Name -cne $runtime.Name) {
            throw "Wrong constructor for $value"
        }
        $slot = 0
        $type = $ctor.Type
        for ($i = 0; $i -lt $app.Arguments.Count; $i++) {
            $field = $app.Arguments[$i]
            if ($i -ge $ctor.Offset -and !(Test-Logical $type.Kids[0] @{})) {
                Assert-Data $field $runtime.Fields[$slot++]
            }
            $type = $type.Open((ConvertTo-Term $field))
        }
        if ($slot -ne $runtime.Fields.Count) { throw "Wrong layout for $value" }
    }

    $entries = Read-Program {
        type N : Type = { Z : N; S (n N) : N }
        type P : Prop = { H : P; Other : P }
        type F : (arr P Type) = { C : (F H) }
        let t : (F Other) = C
        type E (x N) : (arr N Prop) = { R : (E x x) }
        let transport (x N) (y N) (p (E x y)) : N = (match p { R => x })
        type Both : Prop = { Mk (p P) (q P) : Both }
        type Pack : (arr N N Prop) = { Intro (p P) (n N) (m N) : (Pack m n) }
        type Wrapped : (Type 1) = { Wrap (A Type) (p P) (v A) : Wrapped }
        type T : Type = { Tip (p P) : T; Node (p P) (n N) (t T) : T }
        let read (x N) (p (Pack Z (S x))) : N = (match p { Intro h n m => n })
        let depth (t T) : N = (fold t { Tip p => Z; Node p n child ih => (S ih) })
        let tree = (Node H Z (Node H 1 (Tip H)))
        let apply (A Type) (f (arr A N)) (x A) = (f x)
        run (Wrap N H 1)
        run (apply Prop (fn p => Z) P)
        run tree
        run (depth tree)
        run (read 1 (Intro H 2 Z))
        run (match (Mk H H) N { Mk p q => 1 })
        run (match (Intro H 1 2) N { Intro p n m => m })
        run t
        run (transport 2 2 (R 2))
    } $world
    $results = @(Invoke-Core $entries $world)
    if ($entries.Count -ne $results.Count) { throw 'Missing JIT result' }
    for ($i = 0; $i -lt $entries.Count; $i++) {
        Assert-Data (Get-Value $entries[$i].Term) $results[$i]
    }
}
# A single declaration is checked with rigid levels. Instantiation
# substitutes in its body and in references to earlier declarations.
$poly = Invoke-DT {
    universe u v
    type N : Type = { Z : N }
    type P : Prop = { H : P }
    let id (A (Sort u)) (x A) = x
    let apply (A (Sort u)) (B (Sort v)) (f (arr A B)) (x A) = (f x)
    let reorder (A (Sort (max u v))) : (Sort (max v u)) = A
    let conditional (A (Sort (imax u v))) : (Sort (imax (max v u) v)) = A
    type Box (A (Type u)) : (Type u) = { Mk (x A) : (Box A) }
    let unbox (A (Type u)) (b (Box A)) : A = (match b { Mk x => x })
    check (id _ H)
    check (id (Type 2) (Type 1))
    check (at id 0)
    check (Sort (imax u 0))
    check (unbox Type (Mk Type N))
    run (apply N N (id N) (unbox N (Mk _ Z)))
}
if (($poly -join ';') -cne 'P;(Type 2);(pi (A Prop) (pi (x A) A));Type;Type;Z') {
    throw "Universe polymorphism failed $poly"
}
Assert-Rejected 'Type mismatch' { universe u v; let bad (A (Sort u)) : (Sort v) = A }
Assert-Rejected 'Type mismatch' { universe u v; let bad (A (Sort (imax u v))) : (Sort (max u v)) = A }
Assert-Rejected 'universe' { universe u; type Bad (A (Type u)) : Type = { C (a A) : (Bad A) } }
Assert-Rejected 'universe arity' { universe u; let id (A (Sort u)) (x A) = x; check (at id 0 1) }
Assert-Rejected 'Invalid universe' { check (Sort missing) }
Assert-Rejected 'uniformly Prop' { universe u; type U : (Sort u) = { C : U } }
Assert-Rejected 'Conflicting universe' {
    universe u
    let same (A (Sort u)) (B (Sort u)) = A
    check (same Prop Type)
}
& "$PSScriptRoot/Induction.ps1"

# These are ordinary proofs. No axiom for funext or excluded middle is installed.
$ext, $em, $roundTrip, $chosen, $result = Invoke-DT {
    use Logic
    verdict funext
    verdict Classical.em
    type N : Type = { Z : N; S (n N) : N }
    let R (x N) (y N) = (Eq N x y)
    let mk = (Quot.mk N R)
    let lift = (Quot.lift N R N (fn x => x) (fn x y h => h))
    opaque roundTrip (q (Quot N R)) : (Eq (Quot N R) (mk (lift q)) q) = (
        Quot.ind N R (fn q => (Eq (Quot N R) (mk (lift q)) q)) (fn x => (Refl (Quot N R) (mk x))) q
    )
    verdict roundTrip
    noncomputable let chosen = (Classical.choice N (Intro N Z))
    verdict chosen
    let beta : (Eq N (lift (mk 2)) 2) = { rfl }
    opaque two : N = (lift (mk 2))
    run (let proof = (Classical.em False) in two)
}
if ($ext -notmatch 'PROVED  funext' -or $ext -notmatch '(?s)Axioms +1.*\[Logic\] Quot.sound') { throw $ext }
if ($em -notmatch 'PROVED  Classical.em' -or $em -notmatch 'Axioms +3' -or
    $em -notmatch '(?s)Classical.choice.*propext.*Quot.sound.*TCB') { throw $em }
if ($roundTrip -notmatch 'Axioms +0' -or $roundTrip -notmatch 'Quot.ind') { throw $roundTrip }
if ($chosen -notmatch 'Marked noncomputable' -or $chosen -notmatch 'Classical.choice') { throw $chosen }
if ("$result" -ne '(S (S Z))') { throw 'Wrong quotient or opaque lowering' }

# Trace dependencies in types and sealed bodies, including specialized constants.
$assumed, $proved = Invoke-DT {
    universe u
    axiom P : Prop
    axiom unused : P
    axiom post (A (Sort u)) : P
    opaque lemma : P = (post Type)
    let result : P = lemma
    verdict post
    verdict result
}
if ($assumed -notmatch 'ASSUMED  post') { throw $assumed }
if ($proved -notmatch 'PROVED  result' -or $proved -notmatch 'Spec +P' -or
    $proved -notmatch 'Axioms +2' -or $proved -notmatch '\[user\] post' -or $proved -match 'unused') { throw $proved }

Assert-Rejected 'Expected a declaration' { primitive Quot : Type }
Assert-Rejected 'Expected a type' { type N : Type = { Z : N }; axiom lie : Z }
Assert-Rejected 'Type mismatch' { opaque bad : Type = Type }
Assert-Rejected 'Type mismatch' {
    type N : Type = { Z : N }
    opaque x : N = Z
    type F : (arr N Type) = { C : (F Z) }
    let bad : (F x) = C
}
Assert-Rejected 'noncomputable' { type N : Type = {}; axiom x : N; let y = x }
Assert-Rejected 'noncomputable' {
    type N : Type = { Z : N }
    type P : (arr N Prop) = { Wrap (n N) : (P n) }
    axiom x : N
    axiom p : (P x)
    run (match p N { Wrap k => k })
}
Assert-Rejected 'noncomputable' { type N : Type = {}; axiom x : N; noncomputable opaque y = x; run y }
Assert-Rejected 'noncomputable' {
    use Logic
    type N : Type = { Z : N }
    run (Classical.choice N (Intro N Z))
}
Assert-Rejected 'Type mismatch' {
    use Logic
    type N : Type = { Z : N; S (x N) : N }
    let all (x N) (y N) = (Eq N Z Z)
    let bad = (Quot.lift N all N (fn x => x) (fn x y h => h))
}
'All tests passed'
