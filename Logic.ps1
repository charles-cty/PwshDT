# Expose only the public interface. The two-bit choice argument and
# evaluation on a quotient use local helpers.
$logicExports = @(
    'Eq', 'Refl', 'False', 'Not', 'Or', 'Inl', 'Inr', 'Iff', 'Iff.intro', 'Nonempty', 'Intro'
    'propext', 'Classical.choice', 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind', 'Quot.sound'
    'congrArg', 'funext', 'Classical.em'
)

# The four quotient primitives have fixed types and computation rules.
# All other declarations here use the same rules as user programs.
$logic = {
    universe u v
    type Eq (arg $A : Sort u) (arg $x : $A) : (arr $A Prop) = { Refl : (Eq $A $x $x) }
    type False : Prop = {}
    let Not (arg $p : Prop) = arr $p False
    type Or (arg $p $q : Prop) : Prop = { Inl (arg $h : $p) : (Or $p $q); Inr (arg $h : $q) : (Or $p $q) }
    type Iff (arg $p $q : Prop) : Prop = { Iff.intro (arg $f : arr $p $q) (arg $g : arr $q $p) : (Iff $p $q) }
    type Nonempty (arg $A : Sort u) : Prop = { Intro (arg $x : $A) : (Nonempty $A) }

    axiom propext (arg $p $q : Prop) : (arr (Iff $p $q) (Eq Prop $p $q))
    axiom Classical.choice (arg $A : Sort u) : (arr (Nonempty $A) $A)

    primitive Quot (arg $A : Sort u) (arg $r : arr $A $A Prop) : (Sort u)
    primitive Quot.mk (arg $A : Sort u) (arg $r : arr $A $A Prop) : (arr $A (Quot $A $r))
    primitive Quot.lift (arg $A : Sort u) (arg $r : arr $A $A Prop) (arg $B : Sort v) (arg $f : arr $A $B) : (
        arr (pi (arg $x $y : $A) (arr (& $r $x $y) (Eq $B (& $f $x) (& $f $y)))) (Quot $A $r) $B
    )
    primitive Quot.ind (arg $A : Sort u) (arg $r : arr $A $A Prop) (arg $P : arr (Quot $A $r) Prop) : (
        arr (pi (arg $x : $A) (& $P (Quot.mk $A $r $x))) (pi (arg $q : Quot $A $r) (& $P $q))
    )
    axiom Quot.sound (arg $A : Sort u) (arg $r : arr $A $A Prop) (arg $x $y : $A) : (
        arr (& $r $x $y) (Eq (Quot $A $r) (Quot.mk $A $r $x) (Quot.mk $A $r $y))
    )

    # Equality respects application. In the quotient of functions by
    # pointwise equality, evaluation at each x respects that relation.
    opaque congrArg (arg $A : Sort u) (arg $B : Sort v) (arg $f : arr $A $B) (arg $x $y : $A) (arg $e : Eq $A $x $y) : (
        Eq $B (& $f $x) (& $f $y)
    ) = match $e (returns $z $h => Eq $B (& $f $x) (& $f $z)) { Refl => Refl $B (& $f $x) }

    let Pointwise (arg $A : Sort u) (arg $B : arr $A (Sort v)) (arg $f $g : pi (arg $x : $A) (& $B $x)) = (
        pi (arg $x : $A) (Eq (& $B $x) (& $f $x) (& $g $x))
    )
    let evaluate (arg $A : Sort u) (arg $B : arr $A (Sort v)) = (
        let $F = (pi (arg $x : $A) (& $B $x)) in (
            let $r = (Pointwise $A $B) in (
                fn (arg $q : Quot $F $r) (arg $x : $A) => (
                    Quot.lift $F $r (& $B $x) (fn $f => $f $x) (fn $f $g $h => $h $x) $q
                )
            )
        )
    )
    opaque funext (arg $A : Sort u) (arg $B : arr $A (Sort v)) (arg $f $g : pi (arg $x : $A) (& $B $x)) : (
        arr (pi (arg $x : $A) (Eq (& $B $x) (& $f $x) (& $g $x))) (Eq (pi (arg $x : $A) (& $B $x)) $f $g)
    ) = fn $h => (
        let $F = (pi (arg $x : $A) (& $B $x)) in (
            let $r = (Pointwise $A $B) in (
                congrArg (Quot $F $r) $F (evaluate $A $B) (Quot.mk $F $r $f) (Quot.mk $F $r $g) (Quot.sound $F $r $f $g $h)
            )
        )
    )

    # Diaconescu's argument. Pick a bit satisfying each inhabited
    # predicate. Equal predicates must give the same chosen bit.
    type Bit : Type = { Lo : Bit; Hi : Bit }
    let Pred = arr Bit Prop
    type Witness (arg $s : Pred) : Type = { Found (arg $x : Bit) (arg $h : $s $x) : (Witness $s) }
    let value (arg $s : Pred) (arg $w : Witness $s) : Bit = match $w { Found $x $h => $x }
    opaque holds (arg $s : Pred) (arg $w : Witness $s) : $s (value $s $w) = match $w (returns $v => $s (value $s $v)) {
        Found $x $h => $h
    }
    noncomputable let pick (arg $s : Pred) (arg $h : Nonempty (Witness $s)) = Classical.choice (Witness $s) $h
    opaque samePick (arg $s $t : Pred) (arg $h : Nonempty (Witness $s)) (arg $e : Eq Pred $s $t) : (
        pi (arg $k : Nonempty (Witness $t)) (Eq Bit (value $s (pick $s $h)) (value $t (pick $t $k)))
    ) = match $e (returns $r $p => (
        pi (arg $k : Nonempty (Witness $r)) (Eq Bit (value $s (pick $s $h)) (value $r (pick $r $k)))
    )) { Refl => fn $k => Refl Bit (value $s (pick $s $h)) }

    # If p holds, both predicates contain both bits. Otherwise they
    # force different answers. Inspect the two membership proofs.
    let either (arg $p : Prop) (arg $a $x : Bit) = Or $p (Eq Bit $x $a)
    let inhabited (arg $p : Prop) (arg $a : Bit) = (
        let $s = (either $p $a) in (
            Intro (Witness $s) (Found $s $a (Inr $p (Eq Bit $a $a) (Refl Bit $a)))
        )
    )
    opaque coincide (arg $p : Prop) (arg $h : $p) : (Eq Pred (either $p Lo) (either $p Hi)) = (
        funext Bit (fn $x => Prop) (either $p Lo) (either $p Hi) (fn $x => (
            propext (either $p Lo $x) (either $p Hi $x) (
                Iff.intro _ _ (fn $l => Inl $p (Eq Bit $x Hi) $h) (fn $r => Inl $p (Eq Bit $x Lo) $h)
            )
        ))
    )
    let isLo (arg $x : Bit) : Prop = match $x { Lo => Not False | Hi => False }
    opaque move (arg $x $y : Bit) (arg $e : Eq Bit $x $y) : (arr (isLo $x) (isLo $y)) = (
        match $e (returns $z $q => arr (isLo $x) (isLo $z)) { Refl => fn $h => $h }
    )
    opaque absurdBits (arg $x $y : Bit) (arg $a : Eq Bit $x Lo) (arg $b : Eq Bit $y Hi) (arg $e : Eq Bit $x $y) : False = (
        move $y Hi $b (move $x $y $e (& (match $a (returns $z $q => arr (isLo $z) (isLo $x)) {
            Refl => fn $h => $h
        }) (fn $h => $h)))
    )
    opaque decide (arg $p : Prop) (arg $x $y : Bit) (arg $hx : either $p Lo $x) (arg $hy : either $p Hi $y) : (
        arr (arr $p (Eq Bit $x $y)) (Or $p (Not $p))
    ) = fn $eqIf => match $hx {
        Inl $h => Inl $p (Not $p) $h
      | Inr $a => match $hy {
            Inl $h => Inl $p (Not $p) $h
          | Inr $b => Inr $p (Not $p) (fn $h => absurdBits $x $y $a $b (& $eqIf $h))
        }
    }
    opaque Classical.em (arg $p : Prop) : (Or $p (Not $p)) = (
        let $s = either $p Lo in let $t = either $p Hi in (
            let $u = pick $s (inhabited $p Lo) in let $v = pick $t (inhabited $p Hi) in (
                decide $p (value $s $u) (value $t $v) (holds $s $u) (holds $t $v) (fn $h => (
                    samePick $s $t (inhabited $p Lo) (coincide $p $h) (inhabited $p Hi)
                ))
            )
        )
    )
}
