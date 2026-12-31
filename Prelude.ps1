# The prelude has no axioms or host callbacks. Its constructors also
# supply the interpretation of natural, pair and list literals.
$prelude = {
    type Unit : Type = { unit : Unit }
    type Bool : Type = { false : Bool; true : Bool }
    type Nat : Type = { Z : Nat; S (n Nat) : Nat }
    type Option (implicit A Type) : Type = { None : (Option A); Some (x A) : (Option A) }
    type Prod (implicit A Type) (implicit B Type) : Type = { Pair (x A) (y B) : (Prod A B) }
    type Sigma (A Type) (B (arr A Type)) : Type = { Pack (x A) (y (B x)) : (Sigma A B) }
    type List (implicit A Type) : Type = {
        Nil : (List A)
        Cons (x A) (xs (List A)) : (List A)
    }

    let id x = x
    let compose f g x = (f (g x))
    let not (p Bool) : Bool = (match p { true => false; false => true })
    let and (p Bool) (q Bool) : Bool = (match p { true => q; false => false })
    let or (p Bool) (q Bool) : Bool = (match p { true => true; false => q })
    let pred (n Nat) : Nat = (match n { Z => Z; S k => k })
    let rec add (n Nat) (m Nat) : Nat = (match n { Z => m; S k => (add k (S m)) })
    let rec sub (n Nat) (m Nat) : Nat = (match m { Z => n; S k => (sub (pred n) k) })
    let rec mul (n Nat) (m Nat) : Nat = (match n { Z => Z; S k => (add m (mul k m)) })
    let rec eq (n Nat) (m Nat) : Bool = (match n,m {
        case Z Z => true
        case (S i) (S j) => (eq i j)
        case _ _ => false
    })
    let rec lt (n Nat) (m Nat) : Bool = (match n,m {
        case Z (S _) => true
        case (S i) (S j) => (lt i j)
        case _ _ => false
    })
    let gt (n Nat) (m Nat) = (lt m n)

    let head (implicit A Type) (xs (List A)) : (Option A) = (match xs {
        Nil => None
        Cons x _ => (Some x)
    })
    let rec map (implicit A Type) (implicit B Type) (f (arr A B)) (xs (List A)) : (List B) = (
        match xs { Nil => Nil; Cons x tail => (Cons (f x) (map f tail)) }
    )
    let rec foldLeft (implicit A Type) (implicit B Type) (f (arr B A B)) (z B) (xs (List A)) : B = (
        match xs { Nil => z; Cons x tail => (foldLeft f (f z x) tail) }
    )
    let length (implicit A Type) (xs (List A)) : Nat = (foldLeft (fn n x => (S n)) Z xs)
    let reverse (implicit A Type) (xs (List A)) : (List A) = (
        foldLeft (fn ys x => (Cons x ys)) Nil xs
    )
}
