# The same fold handles branching trees and well-founded recursion.
# The relation below allows a recursive call only on the predecessor.
$values = Invoke-DT {
    type N : Type = { Z : N; S (arg $x : N) : N }
    type Eq (arg $A : Type) (arg $x : $A) : (arr $A Prop) = { Refl : (Eq $A $x $x) }
    type W : Type = { Leaf : W; Sup (arg $f : arr N W) : W }
    let depth (arg $w : W) : N = fold $w { Leaf => Z | Sup $f $ih => S (& $ih Z) }
    let tree = Sup (fn $x => Sup (fn $y => Leaf))
    let ok : (Eq N (depth tree) 2) = { rfl }
    run depth tree
    use WellFounded
    type Void : Prop = {}
    let smaller (arg $y $x : N) : Prop = match $x { Z => Void | S $k => Eq N $k $y }
    let wf (arg $x : N) : (Acc N smaller $x) = fold $x (returns $i => Acc N smaller $i) {
        Z => AccIntro N smaller Z (fn $y $p => match $p {})
      | S $k $ih => AccIntro N smaller (S $k) (fn $y $p => match $p (returns $z $e => Acc N smaller $z) { Refl => $ih })
    }
    let next (arg $x : N) : (arr (pi (arg $y : N) (arr (smaller $y $x) N)) N) = (
        match $x (returns $n => arr (pi (arg $y : N) (arr (smaller $y $n) N)) N) {
            Z => fn $ih => Z
          | S $k => fn $ih => S (& $ih $k (Refl N $k))
        }
    )
    let count (arg $x : N) = (& (at wfFix 1 1) N smaller wf (fn $n => N) next $x)
    let counts : (Eq N (count 2) 2) = { rfl }
    run count 3
}
if (($values -join ' ') -cne '(S (S Z)) (S (S (S Z)))') { throw 'Wrong recursive result' }

# A mutual block can start its fold at either family. A nested fold
# also supplies a motive for the container and a branch per constructor.
$values = Invoke-DT {
    universe u
    type N : Type = { Z : N; S (arg $n : N) : N }
    type Eq (arg $A : Type) (arg $x : $A) : (arr $A Prop) = { Refl : (Eq $A $x $x) }
    mutual {
        type T (arg $A : Type u) : (Type u) = { Leaf (arg $x : $A) : (T $A); Join (arg $p : F $A) : (T $A) }
        type F (arg $A : Type u) : (Type u) = { Single (arg $t : T $A) : (F $A) }
    }
    let first (arg $A : Type u) (arg $t : T $A) : $A = fold $t { Leaf $a => $a | Join $f $ih => $ih | Single $t $ih => $ih }
    let firstN = first N (Join N (Single N (Leaf N Z)))
    let ok : (Eq N firstN Z) = { rfl }
    run firstN
    run fold (Single N (Leaf N 1)) N { Single $t $ih => $ih | Join $f $ih => $ih | Leaf $x => $x }
    type List (arg $A : Type) : Type = { Nil : (List $A); Cons (arg $x : $A) (arg $xs : List $A) : (List $A) }
    type Tree : Type = { Node (arg $xs : List Tree) : Tree }
    let tip = Node (Nil Tree)
    let t = Node (Cons Tree tip (Nil Tree))
    let copy (arg $t : Tree) : Tree = fold $t (motives { Tree $x => Tree | List $xs => List Tree }) {
        Node $xs $ys => Node $ys
      | Nil => Nil Tree
      | Cons $h $tail $i $j => Cons Tree $i $j
    }
    let same : (Eq Tree (copy t) t) = { rfl }
    run copy t
}
if (($values -join ' ') -cne 'Z (S Z) (Node (Cons (Node Nil) Nil))') { throw 'Wrong mutual or nested fold' }

Assert-Rejected 'strictly positive' {
    mutual { type A : Type = { Mk (arg $f : arr B A) : A }; type B : Type = { C (arg $a : A) : B } }
}
Assert-Rejected 'strictly positive' {
    type Box (arg $A : Type) : Type = { Mk (arg $f : arr $A $A) : (Box $A) }
    type D : Type = { Pack (arg $d : Box D) : D }
}

# Refinement infers the dependent motive from the target. The impossible
# arm reduces to A -> A, so the kernel can check a complete case.
$values = Invoke-DT {
    type N : Type = { Z : N; S (arg $n : N) : N }
    type Eq (arg $A : Type) (arg $x : $A) : (arr $A Prop) = { Refl : (Eq $A $x $x) }
    type Vec (arg $A : Type) : (arr N Type) = {
        Nil : (Vec $A Z)
        Cons (arg $n : N) (arg $x : $A) (arg $xs : Vec $A $n) : (Vec $A (S $n))
    }
    let tail (arg $A : Type) (arg $n : N) (arg $v : Vec $A (S $n)) : (Vec $A $n) = match $v { Cons $k $x $xs => $xs }
    let cast (arg $x $y : N) (arg $e : Eq N $x $y) (arg $P : arr N Type) (arg $p : $P $x) : (& $P $y) = (
        match $e { Refl => $p }
    )
    type Void : Prop = {}
    let ne (arg $p : Eq N Z (S Z)) : Void = match $p {}
    let vec = Cons N Z 2 (Nil N)
    let ok : (Eq (Vec N Z) (tail N Z vec) (Nil N)) = { rfl }
    run cast Z Z (Refl N Z) (Vec N) (tail N Z vec)

    # A nested container can have a field-dependent index.
    type Tree : Type = { Node (arg $n : N) (arg $children : Vec Tree $n) : Tree }
    let tip = Node Z (Nil Tree)
    let depth (arg $t : Tree) : N = fold $t {
        Node $n $children $d => S $d
      | Nil => Z
      | Cons $k $x $xs $d $rest => $d
    }
    let two : (Eq N (depth (Node 1 (Cons Tree Z tip (Nil Tree)))) 2) = { rfl }
}
if ("$values" -cne 'Nil') { throw 'Wrong index refinement' }
Assert-Rejected 'Incomplete branches' {
    type N : Type = { Z : N }
    type I : (arr N Type) = { C : (I Z) }
    let bad (arg $i : I Z) : (arr N N) = match $i {}
}
