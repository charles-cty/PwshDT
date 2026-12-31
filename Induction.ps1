# The same fold handles branching trees and well-founded recursion.
# The relation below allows a recursive call only on the predecessor.
$values = Invoke-DT {
    type N : Type = { Z : N; S (x N) : N }
    type Eq (A Type) (x A) : (arr A Prop) = { Refl : (Eq A x x) }
    type W : Type = { Leaf : W; Sup (f (arr N W)) : W }
    let depth (w W) : N = (fold w { Leaf => Z; Sup f ih => (S (ih Z)) })
    let tree = (Sup (fn x => (Sup (fn y => Leaf))))
    let ok : (Eq N (depth tree) 2) = { rfl }
    run (depth tree)
    type Acc (A Type) (r (arr A A Prop)) : (arr A Prop) = {
        Intro (x A) (step (pi (y A) (arr (r y x) (Acc A r y)))) : (Acc A r x)
    }
    let Step (A Type) (r (arr A A Prop)) (B (arr A Type)) = (
        pi (x A) (arr (pi (y A) (arr (r y x) (B y))) (B x))
    )
    let fix (A Type) (r (arr A A Prop)) (B (arr A Type)) (f (Step A r B)) (x A) (a (Acc A r x)) : (B x) = (
        fold a (returns z p => (B z)) { Intro n step ih => (f n ih) }
    )
    type Void : Prop = {}
    let smaller (y N) (x N) : Prop = (match x { Z => Void; S k => (Eq N k y) })
    let WellFounded (A Type) (r (arr A A Prop)) = (pi (x A) (Acc A r x))
    let wf (x N) : (Acc N smaller x) = (fold x (returns i => (Acc N smaller i)) {
        Z => (Intro N smaller Z (fn y p => (match p {})))
        S k ih => (Intro N smaller (S k) (fn y p => (match p (returns z e => (Acc N smaller z)) { Refl => ih })))
    })
    let terminates : (WellFounded N smaller) = wf
    let next (x N) : (arr (pi (y N) (arr (smaller y x) N)) N) = (
        match x (returns n => (arr (pi (y N) (arr (smaller y n) N)) N)) {
            Z => (fn ih => Z)
            S k => (fn ih => (S (ih k (Refl N k))))
        }
    )
    let count (x N) = (fix N smaller (fn n => N) next x (wf x))
    let counts : (Eq N (count 2) 2) = { rfl }
    run (count 3)
}
if (($values -join ' ') -cne '(S (S Z)) (S (S (S Z)))') { throw 'Wrong recursive result' }

# A mutual block can start its fold at either family. A nested fold
# also supplies a motive for the container and a branch per constructor.
$values = Invoke-DT {
    universe u
    type N : Type = { Z : N; S (n N) : N }
    type Eq (A Type) (x A) : (arr A Prop) = { Refl : (Eq A x x) }
    mutual {
        type T (A (Type u)) : (Type u) = { Leaf (x A) : (T A); Join (p (F A)) : (T A) }
        type F (A (Type u)) : (Type u) = { Single (t (T A)) : (F A) }
    }
    let first (A (Type u)) (t (T A)) : A = (fold t { Leaf a => a; Join f ih => ih; Single t ih => ih })
    let firstN = (first N (Join N (Single N (Leaf N Z))))
    let ok : (Eq N firstN Z) = { rfl }
    run firstN
    type List (A Type) : Type = { Nil : (List A); Cons (x A) (xs (List A)) : (List A) }
    type Tree : Type = { Node (xs (List Tree)) : Tree }
    let tip = (Node (Nil Tree))
    let t = (Node (Cons Tree tip (Nil Tree)))
    let copy (t Tree) : Tree = (fold t (motives { Tree x => Tree; List xs => (List Tree) }) {
        Node xs ys => (Node ys)
        Nil => (Nil Tree)
        Cons h tail i j => (Cons Tree i j)
    })
    let same : (Eq Tree (copy t) t) = { rfl }
    run (copy t)
}
if (($values -join ' ') -cne 'Z (Node (Cons (Node Nil) Nil))') { throw 'Wrong mutual or nested fold' }

Assert-Rejected 'strictly positive' {
    mutual { type A : Type = { Mk (f (arr B A)) : A }; type B : Type = { C (a A) : B } }
}
Assert-Rejected 'strictly positive' {
    type Box (A Type) : Type = { Mk (f (arr A A)) : (Box A) }
    type D : Type = { Pack (d (Box D)) : D }
}

# Refinement infers the dependent motive from the target. The impossible
# arm reduces to an identity type, so the kernel can check a complete case.
$values = Invoke-DT {
    type N : Type = { Z : N; S (n N) : N }
    type Eq (A Type) (x A) : (arr A Prop) = { Refl : (Eq A x x) }
    type Vec (A Type) : (arr N Type) = {
        Nil : (Vec A Z)
        Cons (n N) (x A) (xs (Vec A n)) : (Vec A (S n))
    }
    let tail (A Type) (n N) (v (Vec A (S n))) : (Vec A n) = (match v { Cons k x xs => xs })
    let cast (x N) (y N) (e (Eq N x y)) (P (arr N Type)) (p (P x)) : (P y) = (
        refine e { Refl => p }
    )
    type Void : Prop = {}
    let ne (p (Eq N Z (S Z))) : Void = (match p {})
    let vec = (Cons N Z 2 (Nil N))
    let ok : (Eq (Vec N Z) (tail N Z vec) (Nil N)) = { rfl }
    run (cast Z Z (Refl N Z) (Vec N) (tail N Z vec))
}
if ("$values" -cne 'Nil') { throw 'Wrong index refinement' }
Assert-Rejected 'Incomplete branches' {
    type N : Type = { Z : N }
    type I : (arr N Type) = { C : (I Z) }
    let bad (i (I Z)) : (arr N N) = (match i {})
}
