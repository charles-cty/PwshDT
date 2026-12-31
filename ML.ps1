# A local scheme captures x but generalizes y. Each reference can
# instantiate y at a different type, including through a local alias.
$values = Invoke-DT {
    type N : Type = { Z : N; S (arg $n : N) : N }
    type B : Type = { T : B; F : B }
    let id $x = $x
    let keep $x = let $f $y = $x in let $a = $f Z in $f T
    run keep T
    run let $f = id in let $g = $f in let $a = $g T in $g Z
    run let $f = fn $x => $x in let $a = $f Type in $f F
    run let $f = (& (fn $k => $k) (fn $x => $x)) in let $a = $f T in $f Z

    type Vec (implicit $A : Type) : (arr N Type) = {
        Nil : (Vec $A Z)
        Cons (arg $n : N) (arg $x : $A) (arg $xs : Vec $A $n) : (Vec $A (S $n))
    }
    let head (implicit $A : Type) (implicit $n : N) (arg $v : Vec $A (S $n)) : $A = match $v { Cons $k $x $xs => $x }
    let empty : (Vec N Z) = Nil
    run head (Cons Z 1 Nil)
    run (& (explicit head) N Z (Cons Z 2 empty))
    let choose (implicit $P : arr N Type) (arg $f : pi (arg $x : N) (& $P $x)) : (& $P Z) = $f Z
    run choose S

    universe u
    type Box (implicit $A : Type u) : (Type u) = { Mk (arg $x : $A) : (Box $A) }
    let unpack (implicit $A : Type u) (arg $b : Box $A) : $A = match $b { Mk $x => $x }
    run unpack (Mk T)
}
if (($values -join ' ') -cne 'T Z F Z (S Z) (S (S Z)) (S Z) T') { throw "Wrong ML instances $values" }

Assert-Rejected 'Type mismatch' {
    type N : Type = { Z : N }
    type B : Type = { T : B }
    let bad $f = let $g = (fn $x => $f $x) in (let $a = (& $g Z) in (& $g T))
}
Assert-Rejected 'Unsolved hole' { let ignore (implicit $A : Type) (arg $x : Type) = $x; check ignore Prop }

# Rows are tried in source order. The first matched parameter decreases.
$values = Invoke-DT {
    type N : Type = { Z : N; S (arg $n : N) : N }
    let pred2 (arg $x : N) = match $x { S (S $k) => $k | _ => Z }
    let bothZero (arg $x $y : N) = match $x,$y { case Z Z => 1 | case _ _ => Z }
    let rec min (arg $x $y : N) : N = match $x,$y {
        case (S $a) (S $b) => S (min $a $b)
      | case _ _ => Z
    }
    let rec plus (arg $a $n : N) : N = match $n { Z => $a | S $k => plus (S $a) $k }
    run bothZero 0 0
    run pred2 1
    run pred2 4
    run min 3 1
    run plus 1 2
    run let rec $copy (arg $x : N) = (match $x { Z => Z | S $k => S (& $copy $k) }) in (& $copy 1)
    run let $f $x = $x in (& $f Z)
}
if (($values -join ' ') -cne '(S Z) Z (S (S Z)) (S Z) (S (S (S Z))) (S Z) Z') { throw "Wrong match $values" }
Assert-Rejected 'must decrease' {
    type N : Type = { Z : N; S (arg $n : N) : N }
    let rec loop (arg $x : N) : N = match $x { Z => Z | S $k => loop $x }
}
Assert-Rejected 'Incomplete branches' {
    type N : Type = { Z : N; S (arg $n : N) : N }
    let f (arg $x : N) : N = match $x { Z => Z | S (S $k) => $k }
}

# Build 2^18 successors with a shallow tree of calls. Traversal needs
# bounded stack even through an indirect call in a branch under a let.
$values = Invoke-DT {
    type N : Type = { Z : N; S (arg $n : N) : N }
    let twice (arg $f : arr N N) (arg $x : N) = $f (& $f $x)
    let eight (arg $f : arr N N) = twice (twice (twice $f))
    let build = eight (eight (eight (eight (eight (eight S)))))
    let rec root (arg $x : N) : N = match $x { Z => $x | S $k => root $k }
    let apply (arg $f : arr N N) (arg $x : N) = $f $x
    let rec last (arg $x $acc : N) : N = match $x {
        Z => $acc
      | S $k => let $y = $x in (apply (fn $a => last $k $a) $y)
    }
    let both (arg $x $y : N) = match $x { Z => $y | S $k => $x }
    let guarded (arg $n $p : N) : N = fold $n {
        Z => Z
      | S $k $ih => match $p { Z => $ih | S $j => both $ih $ih }
    }
    let deep = build Z
    run root deep
    run last deep Z
    run guarded deep Z
    run deep
}
if (($values[0..2] -join ' ') -cne 'Z (S Z) Z') { throw 'Incorrect tail recursion' }
if ($values[3].ToString().Length -ne 4 * 262144 + 1) { throw 'Incomplete deep output' }

# Construct and inspect a shared node on a CLR worker with no runspace.
$zero, $step = Invoke-DT {
    type N : Type = { Z : N; S (arg $n : N) : N }
    run Z
    run fn (arg $x : N) => match $x { Z => S $x | S $k => $k }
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
    type Same (arg $x : Nat) : (arr Nat Prop) = { Refl : (Same $x $x) }
    let sum : (Same (foldLeft add Z @(1,2)) 3) = { rfl }
    run (@(1,2) | map S | reverse | head)
    run foldLeft add Z @(1,2)
    run (1 + 2 * 2)
    run (2 -lt 3)
    run let $local $x = (Some $x) in ((& $local Z), (& $local true))
}
$expected = @(
    '(Some (S (S (S Z))))', '(S (S (S Z)))', '(S (S (S (S (S Z)))))'
    'true', '(Pair (Some Z) (Some true))'
)
if (($values -join ' ') -cne ($expected -join ' ')) { throw "Wrong prelude results $values" }

# Branch separators stay outside parenthesized value pipelines.
$values = Invoke-DT {
    use Prelude
    let shadow (arg $S : Nat) : Nat = match $S { Z => Z | S $k => ($k | S) }
    let keep (arg $n : Nat) = match $n { Z => Z; case $v => $v }
    let inc : arr Nat Nat = fn $x => ($x + 1)
    let mk (implicit $A $B : Type) (arg $a : $A) (arg $b : $B) : Prod $A $B = Pair $a $b
    let choose (arg $n : Nat) = match $n { Z => fn $x => S $x | S $k => fn $x => $x }
    let dep (arg $P : arr Nat Type) (arg $x : P Z) = $x
    let twiceLocal $inc $x = inc (inc $x)
    run twiceLocal (fn $x => S (S $x)) Z
    run compose inc inc Z
    run shadow 1
    run keep 1
    run let $f $x = inc $x in $f Z
    run mk 1 true
    run the (List Nat) Nil
    run (& (choose Z) 2)
    check the Type Nat
    check the Prop (pi (arg $P : Prop) (arr $P $P))
    check dep
}
$expected = @(
    '(S (S (S (S Z))))', '(S (S Z))'
    '(S Z)', '(S Z)', '(S Z)', '(Pair (S Z) true)', 'Nil', '(S (S (S Z)))', 'Type', 'Prop'
    '(pi (arg $P : (arr Nat Type)) (pi (arg $x : (& $P Z)) (& $P Z)))'
)
if (($values -join '/') -cne ($expected -join '/')) { throw "Wrong surface results $values" }

# Inlining both occurrences of ih would take 2^32 recursive calls.
$shared = Invoke-DT {
    use Prelude
    let both (arg $x $y : Nat) = match $x { Z => $y | S $k => $x }
    let copy (arg $x : Nat) = fold $x { Z => Z | S $k $ih => S (both $ih $ih) }
    run copy 32
}
if ($shared.ToString().Length -ne 129) { throw 'Wrong shared fold' }

# A proof can occur between live arguments and in a recursive telescope.
$sum, $one, $nil, $empty, $make = Invoke-DT {
    use Prelude
    type P : Prop = { H : P }
    let rec move (arg $n : Nat) (arg $p : P) (arg $m : Nat) : Nat = match $n { Z => $m | S $k => move $k $p (S $m) }
    let pass (arg $A : Type) (arg $x : $A) (arg $p : P) (arg $y : Nat) = $x
    let take (arg $f : arr P Nat Nat) = $f H Z
    run move 3 H 1
    run take (pass Nat 1)
    run (& (explicit Nil) Nat)
    run (& (explicit Nil) Bool)
    run fn (arg $n : Nat) => let $a = (S $n) in (fn (arg $m : Nat) => $m)
}
if ("$sum $one" -cne '(S (S (S (S Z)))) (S Z)') { throw 'Incorrect calling convention' }
if (![object]::ReferenceEquals($nil, $empty)) { throw 'Repeated empty constructor' }
if (![object]::ReferenceEquals($make.Invoke($one), $make.Invoke($sum))) { throw 'Repeated closed function' }
