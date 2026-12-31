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

    universe u
    type Box (implicit A (Type u)) : (Type u) = { Mk (x A) : (Box A) }
    let unpack (implicit A (Type u)) (b (Box A)) : A = (match b { Mk x => x })
    run (unpack (Mk T))
}
if (($values -join ' ') -cne 'T Z F Z (S Z) (S (S Z)) (S Z) T') { throw "Wrong ML instances $values" }

Assert-Rejected 'Type mismatch' {
    type N : Type = { Z : N }
    type B : Type = { T : B }
    let bad f = (let g = (fn x => (f x)) in (let a = (g Z) in (g T)))
}
Assert-Rejected 'Unsolved hole' { let ignore (implicit A Type) (x Type) = x; check (ignore Prop) }

# Rows are tried in source order. The first matched parameter decreases.
$values = Invoke-DT {
    type N : Type = { Z : N; S (n N) : N }
    let pred2 (x N) = (match x { S (S k) => k; _ => Z })
    let bothZero (x N) (y N) = (match x,y { case Z Z => 1; case _ _ => Z })
    let rec min (x N) (y N) : N = (match x,y {
        case (S a) (S b) => (S (min a b))
        case _ _ => Z
    })
    let rec plus (a N) (n N) : N = (match n { Z => a; S k => (plus (S a) k) })
    run (bothZero 0 0)
    run (pred2 1)
    run (pred2 4)
    run (min 3 1)
    run (plus 1 2)
    run (let rec copy (x N) = (match x { Z => Z; S k => (S (copy k)) }) in (copy 1))
    run (let f x = x in (f Z))
}
if (($values -join ' ') -cne '(S Z) Z (S (S Z)) (S Z) (S (S (S Z))) (S Z) Z') { throw "Wrong match $values" }
Assert-Rejected 'must decrease' {
    type N : Type = { Z : N; S (n N) : N }
    let rec loop (x N) : N = (match x { Z => Z; S k => (loop x) })
}
Assert-Rejected 'Incomplete branches' {
    type N : Type = { Z : N; S (n N) : N }
    let f (x N) : N = (match x { Z => Z; S (S k) => k })
}

# Build 2^18 successors with a shallow tree of calls. Traversal needs
# bounded stack even through an indirect call in a branch under a let.
$values = Invoke-DT {
    type N : Type = { Z : N; S (n N) : N }
    let twice (f (arr N N)) (x N) = (f (f x))
    let eight (f (arr N N)) = (twice (twice (twice f)))
    let build = (eight (eight (eight (eight (eight (eight S))))))
    let rec root (x N) : N = (match x { Z => x; S k => (root k) })
    let apply (f (arr N N)) (x N) = (f x)
    let rec last (x N) (acc N) : N = (match x {
        Z => acc
        S k => (let y = x in (apply (fn a => (last k a)) y))
    })
    let both (x N) (y N) = (match x { Z => y; S k => x })
    let guarded (n N) (p N) : N = (fold n {
        Z => Z
        S k ih => (match p { Z => ih; S j => (both ih ih) })
    })
    let deep = (build Z)
    run (root deep)
    run (last deep Z)
    run (guarded deep Z)
    run deep
}
if (($values[0..2] -join ' ') -cne 'Z (S Z) Z') { throw 'Incorrect tail recursion' }
if ($values[3].ToString().Length -ne 4 * 262144 + 1) { throw 'Incomplete deep output' }

# Construct and inspect a shared node on a CLR worker with no runspace.
$zero, $step = Invoke-DT {
    type N : Type = { Z : N; S (n N) : N }
    run Z
    run (fn (x N) => (match x { Z => (S x); S k => k }))
}
$one = [Threading.Tasks.Task[object]]::Factory.StartNew($step, $zero).GetAwaiter().GetResult()
if (![object]::ReferenceEquals($one.Fields[0], $zero) -or "$one" -cne '(S Z)') { throw 'Lost shared node' }
$node = $one.GetType()
if (!$node.IsSealed -or $node.GetFields().Where({ !$_.IsInitOnly }).Count) { throw 'Expected a sealed node with read-only fields' }
foreach ($assembly in $node.Assembly, $step.Method.Module.Assembly) {
    if ($assembly.GetReferencedAssemblies().Name -match 'PowerShell|System.Management.Automation') {
        throw "Host dependency in $assembly"
    }
}

# Use the same recursive library function in a proof and in JIT code.
$values = Invoke-DT {
    use Prelude
    type Same (x Nat) : (arr Nat Prop) = { Refl : (Same x x) }
    let sum : (Same (foldLeft add Z @(1,2)) 3) = { rfl }
    run (@(1,2) | map S | reverse | head)
    run (foldLeft add Z @(1,2))
    run (1 + 2 * 2)
    run (2 -lt 3)
    run (let local x = (Some x) in ((local Z), (local true)))
}
$expected = @(
    '(Some (S (S (S Z))))', '(S (S (S Z)))', '(S (S (S (S (S Z)))))'
    'true', '(Pair (Some Z) (Some true))'
)
if (($values -join ' ') -cne ($expected -join ' ')) { throw "Wrong prelude results $values" }

# Inlining both occurrences of ih would take 2^32 recursive calls.
$shared = Invoke-DT {
    use Prelude
    let both (x Nat) (y Nat) = (match x { Z => y; S k => x })
    let copy (x Nat) = (fold x { Z => Z; S k ih => (S (both ih ih)) })
    run (copy 32)
}
if ($shared.ToString().Length -ne 129) { throw 'Wrong shared fold' }

# A proof can occur between live arguments and in a recursive telescope.
$sum, $one, $nil, $empty, $make = Invoke-DT {
    use Prelude
    type P : Prop = { H : P }
    let rec move (n Nat) (p P) (m Nat) : Nat = (match n { Z => m; S k => (move k p (S m)) })
    let pass (A Type) (x A) (p P) (y Nat) = x
    let take (f (arr P Nat Nat)) = (f H Z)
    run (move 3 H 1)
    run (take (pass Nat 1))
    run (& (explicit Nil) Nat)
    run (& (explicit Nil) Bool)
    run (fn (n Nat) => (let a = (S n) in (fn (m Nat) => m)))
}
if ("$sum $one" -cne '(S (S (S (S Z)))) (S Z)') { throw 'Incorrect calling convention' }
if (![object]::ReferenceEquals($nil, $empty)) { throw 'Repeated empty constructor' }
if (![object]::ReferenceEquals($make.Invoke($one), $make.Invoke($sum))) { throw 'Repeated closed function' }
