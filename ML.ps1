# A local scheme captures x but generalizes y. Each reference can
# instantiate y at a different type, including through a local alias.
$values = Invoke-DT {
    type N : Type = { Z : N; S (n N) : N }
    type B : Type = { T : B; F : B }
    let id x = x
    let keep x = (let f = (fn y => x) in (let a = (f Z) in (f T)))
    run (keep T)
    run (let f = id in (let g = f in (let a = (g T) in (g Z))))
    run (let f = (fn x => x) in (let a = (f Type) in (f F)))
    run (let f = (& (fn k => k) (fn x => x)) in (let a = (f T) in (f Z)))

    type Vec (implicit A Type) : (arr N Type) = {
        Nil : (Vec A Z)
        Cons (n N) (x A) (xs (Vec A n)) : (Vec A (S n))
    }
    let head (implicit A Type) (implicit n N) (v (Vec A (S n))) : A = (match v { Cons k x xs => x })
    let empty : (Vec N Z) = Nil
    run (head (Cons Z 1 Nil))
    run (& (explicit head) N Z (Cons Z 2 empty))
    let choose (implicit P (arr N Type)) (f (pi (x N) (P x))) : (P Z) = (f Z)
    run (choose S)
}
if (($values -join ' ') -cne 'T Z F Z (S Z) (S (S Z)) (S Z)') { throw "Wrong ML instances $values" }

Assert-Rejected 'Type mismatch' {
    type N : Type = { Z : N }
    type B : Type = { T : B }
    let bad f = (let g = (fn x => (f x)) in (let a = (g Z) in (g T)))
}
Assert-Rejected 'Unsolved hole' { let ignore (implicit A Type) (x Type) = x; check (ignore Prop) }
