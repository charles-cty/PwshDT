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
    type Eq (A (Sort u)) (x A) : (arr A Prop) = { Refl : (Eq A x x) }
    type False : Prop = {}
    let Not (p Prop) = (arr p False)
    type Or (p Prop) (q Prop) : Prop = { Inl (h p) : (Or p q); Inr (h q) : (Or p q) }
    type Iff (p Prop) (q Prop) : Prop = { Iff.intro (f (arr p q)) (g (arr q p)) : (Iff p q) }
    type Nonempty (A (Sort u)) : Prop = { Intro (x A) : (Nonempty A) }

    axiom propext (p Prop) (q Prop) : (arr (Iff p q) (Eq Prop p q))
    axiom Classical.choice (A (Sort u)) : (arr (Nonempty A) A)

    primitive Quot (A (Sort u)) (r (arr A A Prop)) : (Sort u)
    primitive Quot.mk (A (Sort u)) (r (arr A A Prop)) : (arr A (Quot A r))
    primitive Quot.lift (A (Sort u)) (r (arr A A Prop)) (B (Sort v)) (f (arr A B)) : (
        arr (pi (x A) (y A) (arr (r x y) (Eq B (f x) (f y)))) (Quot A r) B
    )
    primitive Quot.ind (A (Sort u)) (r (arr A A Prop)) (P (arr (Quot A r) Prop)) : (
        arr (pi (x A) (P (Quot.mk A r x))) (pi (q (Quot A r)) (P q))
    )
    axiom Quot.sound (A (Sort u)) (r (arr A A Prop)) (x A) (y A) : (
        arr (r x y) (Eq (Quot A r) (Quot.mk A r x) (Quot.mk A r y))
    )

    # Equality respects application. In the quotient of functions by
    # pointwise equality, evaluation at each x respects that relation.
    opaque congrArg (A (Sort u)) (B (Sort v)) (f (arr A B)) (x A) (y A) (e (Eq A x y)) : (
        Eq B (f x) (f y)
    ) = (match e (returns z h => (Eq B (f x) (f z))) { Refl => (Refl B (f x)) })

    let Pointwise (A (Sort u)) (B (arr A (Sort v))) (f (pi (x A) (B x))) (g (pi (x A) (B x))) = (
        pi (x A) (Eq (B x) (f x) (g x))
    )
    let evaluate (A (Sort u)) (B (arr A (Sort v))) = (
        let F = (pi (x A) (B x)) in (
            let r = (Pointwise A B) in (
                fn (q (Quot F r)) (x A) => (
                    Quot.lift F r (B x) (fn f => (f x)) (fn f g h => (h x)) q
                )
            )
        )
    )
    opaque funext (A (Sort u)) (B (arr A (Sort v))) (f (pi (x A) (B x))) (g (pi (x A) (B x))) : (
        arr (pi (x A) (Eq (B x) (f x) (g x))) (Eq (pi (x A) (B x)) f g)
    ) = (fn h => (
        let F = (pi (x A) (B x)) in (
            let r = (Pointwise A B) in (
                congrArg (Quot F r) F (evaluate A B) (Quot.mk F r f) (Quot.mk F r g) (Quot.sound F r f g h)
            )
        )
    ))

    # Diaconescu's argument. Pick a bit satisfying each inhabited
    # predicate. Equal predicates must give the same chosen bit.
    type Bit : Type = { Lo : Bit; Hi : Bit }
    let Pred = (arr Bit Prop)
    type Witness (s Pred) : Type = { Found (x Bit) (h (s x)) : (Witness s) }
    let value (s Pred) (w (Witness s)) : Bit = (match w { Found x h => x })
    opaque holds (s Pred) (w (Witness s)) : (s (value s w)) = (
        match w (returns v => (s (value s v))) { Found x h => h }
    )
    noncomputable let pick (s Pred) (h (Nonempty (Witness s))) = (
        Classical.choice (Witness s) h
    )
    opaque samePick (s Pred) (t Pred) (h (Nonempty (Witness s))) (e (Eq Pred s t)) : (
        pi (k (Nonempty (Witness t))) (Eq Bit (value s (pick s h)) (value t (pick t k)))
    ) = (match e (returns r p => (
        pi (k (Nonempty (Witness r))) (Eq Bit (value s (pick s h)) (value r (pick r k)))
    )) { Refl => (fn k => (Refl Bit (value s (pick s h)))) })

    # If p holds, both predicates contain both bits. Otherwise they
    # force different answers. Inspect the two membership proofs.
    let either (p Prop) (a Bit) (x Bit) = (Or p (Eq Bit x a))
    let inhabited (p Prop) (a Bit) = (
        let s = (either p a) in (
            Intro (Witness s) (Found s a (Inr p (Eq Bit a a) (Refl Bit a)))
        )
    )
    opaque coincide (p Prop) (h p) : (Eq Pred (either p Lo) (either p Hi)) = (
        funext Bit (fn x => Prop) (either p Lo) (either p Hi) (fn x => (
            propext (either p Lo x) (either p Hi x) (
                Iff.intro _ _ (fn l => (Inl p (Eq Bit x Hi) h)) (fn r => (Inl p (Eq Bit x Lo) h))
            )
        ))
    )
    let isLo (x Bit) : Prop = (match x { Lo => (Not False); Hi => False })
    opaque move (x Bit) (y Bit) (e (Eq Bit x y)) : (arr (isLo x) (isLo y)) = (
        match e (returns z q => (arr (isLo x) (isLo z))) { Refl => (fn h => h) }
    )
    opaque absurdBits (x Bit) (y Bit) (a (Eq Bit x Lo)) (b (Eq Bit y Hi)) (e (Eq Bit x y)) : False = (
        move y Hi b (move x y e (& (match a (returns z q => (arr (isLo z) (isLo x))) {
            Refl => (fn h => h)
        }) (fn h => h)))
    )
    opaque decide (p Prop) (x Bit) (y Bit) (hx (either p Lo x)) (hy (either p Hi y)) : (
        arr (arr p (Eq Bit x y)) (Or p (Not p))
    ) = (fn eqIf => (match hx {
        Inl h => (Inl p (Not p) h)
        Inr a => (match hy {
            Inl h => (Inl p (Not p) h)
            Inr b => (Inr p (Not p) (fn h => (absurdBits x y a b (eqIf h))))
        })
    }))
    opaque Classical.em (p Prop) : (Or p (Not p)) = (
        let s = (either p Lo) in (let t = (either p Hi) in (
            let u = (pick s (inhabited p Lo)) in (let v = (pick t (inhabited p Hi)) in (
                decide p (value s u) (value t v) (holds s u) (holds t v) (fn h => (
                    samePick s t (inhabited p Lo) (coincide p h) (inhabited p Hi)
                ))
            ))
        ))
    )
}
