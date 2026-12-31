# The prelude has no axioms or host callbacks. Its constructors also
# supply the interpretation of natural, pair and list literals.
$prelude = {
    type Unit : Type = { unit : Unit }
    type Bool : Type = { false : Bool; true : Bool }
    type Nat : Type = { Z : Nat; S (arg $n : Nat) : Nat }
    type Option (implicit $A : Type) : Type = { None : (Option $A); Some (arg $x : $A) : (Option $A) }
    type Prod (implicit $A $B : Type) : Type = { Pair (arg $x : $A) (arg $y : $B) : (Prod $A $B) }
    type Sigma (arg $A : Type) (arg $B : arr $A Type) : Type = { Pack (arg $x : $A) (arg $y : $B $x) : (Sigma $A $B) }
    type List (implicit $A : Type) : Type = {
        Nil : (List $A)
        Cons (arg $x : $A) (arg $xs : List $A) : (List $A)
    }

    universe u
    let the (arg $A : Sort u) (arg $x : $A) : $A = $x
    let id $x = $x
    let compose $f $g $x = $f (& $g $x)
    let not (arg $p : Bool) : Bool = match $p { true => false | false => true }
    let and (arg $p $q : Bool) : Bool = match $p { true => $q | false => false }
    let or (arg $p $q : Bool) : Bool = match $p { true => true | false => $q }
    let pred (arg $n : Nat) : Nat = match $n { Z => Z | S $k => $k }
    let rec add (arg $n $m : Nat) : Nat = match $n { Z => $m | S $k => add $k (S $m) }
    let rec sub (arg $n $m : Nat) : Nat = match $m { Z => $n | S $k => sub (pred $n) $k }
    let rec mul (arg $n $m : Nat) : Nat = match $n { Z => Z | S $k => add $m (mul $k $m) }
    let rec eq (arg $n $m : Nat) : Bool = match $n,$m {
        case Z Z => true
      | case (S $i) (S $j) => eq $i $j
      | case _ _ => false
    }
    let rec lt (arg $n $m : Nat) : Bool = match $n,$m {
        case Z (S _) => true
      | case (S $i) (S $j) => lt $i $j
      | case _ _ => false
    }
    let gt (arg $n $m : Nat) = lt $m $n

    let head $xs = match $xs { Nil => None | Cons $x _ => Some $x }
    let rec map $f $xs = match $xs {
        Nil => Nil
      | Cons $x $tail => Cons (& $f $x) (map $f $tail)
    }
    let rec foldLeft $f $z $xs = match $xs {
        Nil => $z
      | Cons $x $tail => foldLeft $f (& $f $z $x) $tail
    }
    let length $xs = foldLeft (fn $n _ => S $n) Z $xs
    let reverse $xs = foldLeft (fn $ys $x => Cons $x $ys) Nil $xs
}
