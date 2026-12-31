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
