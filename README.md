# PwshDT

PwshDT is a dependently typed functional programming language and/or interactive theorem prover (via CIC), implemented in PowerShell 7 + .NET.

Its core is a small CIC kernel. The kernel supports impredicative `Prop`, universe polymorphism, proof irrelevance, function eta, and axiom K. It checks inductive, mutual, and nested families for strict positivity and structural recursion.

The elaborator adds leading implicit arguments, local let-polymorphism, and dependent pattern matching.
The tactic system supports backtracking, goal matching, and optional host extensions via `New-DTTactic`.
At runtime, types and proofs are erased.

The built-in `Prelude` library provides common data types (`Unit`, `Bool`, `Nat`, `Option`, `Prod`, `Sigma`, `List`) and basic functions.
The built-in `Logic` library provides equality, quotients, `funext`, and `Classical.em`.
The built-in `WellFounded` library provides accessibility and well-founded recursion (`wfFix`).

`Get-DTVerdict` checks submitted proofs against a separate specification and audits required axioms.

## Requirements

- PowerShell 7.5 or later

## Usage

Import the module from the repository root:

```powershell
Import-Module ./PwshDT.psm1
```

Run the test suite:

```powershell
./Tests.ps1
```

## Examples

### Example 1: Functional programming and JIT execution

This example uses `Prelude`, implicit parameters, structural recursion, local let-polymorphism, operators, pipelines, and `run`.

```powershell
Import-Module ./PwshDT.psm1

Invoke-DT {
    use Prelude

    type Tree (implicit A Type) : Type = {
        Leaf (x A) : (Tree A)
        Node (l (Tree A)) (r (Tree A)) : (Tree A)
    }

    let rec mapTree f t = (match t {
        Leaf x => (Leaf (f x))
        Node l r => (Node (mapTree f l) (mapTree f r))
    })

    let dupPair x = (
        let wrap y = ($x, $y) in ((wrap true), (wrap 2))
    )

    let sample = (Node (Leaf 1) (Node (Leaf 2) (Leaf 3)))
    run (mapTree (fn (x Nat) => ($x + $x * 2)) sample)
    run (@(1, 2, 3) | map (fn (x Nat) => ($x + 1)) | reverse | head)
    run (dupPair Z)
}
```

Output:

```text
(Node (Leaf (S (S (S Z)))) (Node (Leaf (S (S (S (S (S (S Z))))))) (Leaf (S (S (S (S (S (S (S (S (S Z))))))))))))
(Some (S (S (S (S Z)))))
(Pair (Pair Z true) (Pair Z (S (S Z))))
```

### Example 2: Dependent types and tactic proofs

This example defines a length-indexed vector `Vec`, writes a total `headVec`, and proves `plus n Z = n` with tactics.
`check` prints the type of a proof. `run` compiles and executes computational code after erasing proofs and types.

```powershell
Import-Module ./PwshDT.psm1

Invoke-DT {
    use Prelude
    use Logic

    type Vec (implicit A Type) : (arr Nat Type) = {
        VNil : (Vec A Z)
        VCons (n Nat) (x A) (xs (Vec A n)) : (Vec A (S n))
    }

    let rec plus (x Nat) (y Nat) : Nat = (match x {
        Z => y
        S k => (S (plus k y))
    })

    let append (implicit A Type) (implicit m Nat) (implicit n Nat) (xs (Vec A m)) (ys (Vec A n)) : (Vec A (plus m n)) = (
        fold xs (returns i v => (Vec A (plus i n))) {
            VNil => ys
            VCons k x tail ih => (VCons (plus k n) x ih)
        }
    )

    let headVec (implicit A Type) (implicit n Nat) (xs (Vec A (S n))) : A = (
        match xs { VCons k x tail => x }
    )

    let congS (x Nat) (y Nat) (e (Eq Nat x y)) : (Eq Nat (S x) (S y)) = {
        cases e { Refl => { rfl } }
    }
    let plusZero (n Nat) : (Eq Nat (plus n Z) n) = {
        induction n {
            Z => { rfl }
            S k ih => { apply congS; assumption }
        }
    }

    let v1 = (VCons Z 1 VNil)
    let v2 = (VCons 1 2 (VCons Z 3 VNil))
    let v12 = (append v1 v2)

    check (plusZero 3)
    run (headVec v12)
}
```

Output:

```text
(((Eq Nat) ((plus (S (S (S Z)))) Z)) (S (S (S Z))))
(S Z)
```

## Syntax Notes

- Do not use `$` in binders or pattern variables, such as `let f x = ...` or `fn (x Nat) => ...`.
- In normal calls like `(f x)` or `(S x)`, `$` is optional.
- In operator expressions and comma/array literals like `($x + 1)` or `($x, $y)`, variables require `$`.
- Constructor names share a flat namespace. `Prelude` already defines `Nil` and `Cons` for `List`.
- Use `check` for types and proofs. Use `run` for runtime values.
- Treat runtime values as read-only. The host can access the `Fields` array directly. Changing an element can affect other results that share the same node.
- Built-in libraries are `use Prelude`, `use Logic`, and `use WellFounded`.
- `Get-DTVerdict` checks a proof script against a specification and reports required axioms.

## Module Layout

- `Core.psm1`, `Universes.ps1`, `Evaluation.ps1` - Terms, universe levels, and conversion
- `Kernel.ps1`, `Inductive.ps1` - Type checking, positivity, and structural recursion
- `Elaboration.ps1`, `Patterns.ps1`, `Tactic.ps1`, `Meta.ps1` - Elaboration, pattern matching, tactics, and host tactic extensions
- `Emit.psm1` - Erasure and .NET IL code generation
- `Prelude.ps1`, `Logic.ps1` - Standard data types, equality, quotients, and classical logic
- `Verdict.ps1` - Proof verification and axiom auditing (`Get-DTVerdict`)
- `PwshDT.psm1` - Parser and public exports (`Invoke-DT`, `Get-DTVerdict`, `New-DTTactic`)
- `Tests.ps1`, `Properties.ps1`, `Induction.ps1`, `ML.ps1`, `TacticTests.ps1`, `Comparator.ps1` - Tests
