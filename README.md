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
- .NET runtime for `dotnet` execution of compiled programs

## Usage

Import the module from the repository root.

```powershell
Import-Module ./PwshDT.psm1
```

Run the test suite.

```powershell
./Tests.ps1
```

## Examples

### Functional programming and JIT execution

This example uses `Prelude`, implicit parameters, structural recursion, local let-polymorphism, operators, pipelines, and `run`.

```powershell
Import-Module ./PwshDT.psm1

Invoke-DT {
    use Prelude

    type Tree (implicit $A : Type) : Type = {
        Leaf (arg $x : $A) : Tree $A
        Node (arg $l $r : Tree $A) : Tree $A
    }

    let rec mapTree $f $t = match $t {
        Leaf $x    => Leaf (f $x)
      | Node $l $r => Node (mapTree $f $l) (mapTree $f $r)
    }

    let dupPair $x = let $wrap $y = ($x, $y) in ((wrap true), (wrap 2))
    let triple : arr Nat Nat = fn $x => ($x * 3)
    let sample = Node (Leaf 1) (Node (Leaf 2) (Leaf 3))
    run mapTree triple sample
    run (@(1, 2, 3) | map (fn (arg $x : Nat) => ($x + 1)) | reverse | head)
    run dupPair Z
} | ForEach-Object { $_.ToString() }
```

Expected output

```text
(Node (Leaf (S (S (S Z)))) (Node (Leaf (S (S (S (S (S (S Z))))))) (Leaf (S (S (S (S (S (S (S (S (S Z))))))))))))
(Some (S (S (S (S Z)))))
(Pair (Pair Z true) (Pair Z (S (S Z))))
```

### Dependent types and tactic proofs

This example defines a length-indexed vector `Vec`, writes a total `headVec`, and proves `plus n Z = n` with tactics.
`check` prints the type of a proof. `run` compiles and executes computational code after erasing proofs and types.

```powershell
Import-Module ./PwshDT.psm1

Invoke-DT {
    use Prelude
    use Logic

    type Vec (implicit $A : Type) : arr Nat Type = {
        VNil : Vec $A Z
        VCons (arg $n : Nat) (arg $x : $A) (arg $xs : Vec $A $n) : Vec $A (S $n)
    }

    let rec plus (arg $x $y : Nat) : Nat = match $x {
        Z    => $y
      | S $k => S (plus $k $y)
    }

    let append (implicit $A : Type) (implicit $m $n : Nat) (arg $xs : Vec $A $m) (arg $ys : Vec $A $n) : Vec $A (plus $m $n) = (
        fold $xs (returns $i $v => Vec $A (plus $i $n)) {
            VNil                   => $ys
          | VCons $k $x $tail $ih  => VCons (plus $k $n) $x $ih
        }
    )

    let headVec (implicit $A : Type) (implicit $n : Nat) (arg $xs : Vec $A (S $n)) : $A = match $xs {
        VCons $k $x $tail => $x
    }

    let congS (arg $x $y : Nat) (arg $e : Eq Nat $x $y) : Eq Nat (S $x) (S $y) = {
        cases $e { Refl => { rfl } }
    }
    let plusZero (arg $n : Nat) : Eq Nat (plus $n Z) $n = {
        induction $n {
            Z        => { rfl }
          | S $k $ih => { apply congS; assumption }
        }
    }

    let v1 = VCons Z 1 VNil
    let v2 = VCons 1 2 (VCons Z 3 VNil)
    let v12 = append v1 v2

    check plusZero 3
    run headVec v12
} | ForEach-Object { $_.ToString() }
```

Expected output

```text
(Eq Nat (plus (S (S (S Z))) Z) (S (S (S Z))))
(S Z)
```

## Compile a program

Put library declarations in `Arithmetic.dt`:

```powershell
use Prelude
let twice (arg $n : Nat) = ($n + $n)
```

Put the program in `Main.dt`:

```powershell
use Arithmetic
run twice 2
```

Compile and start it:

```powershell
Import-Module ./PwshDT.psm1
Export-DTModule Main ./Main.dll ./Main.dt
dotnet ./Main.dll
```

`Export-DTModule` also accepts a script block. It emits `Main.dll` and
`Main.runtimeconfig.json`. Deploy both files with a compatible .NET runtime.
The DLL contains the required dependency code and value representation.
Top-level `run` and `check` commands write their results to standard output.
Program startup does not require PowerShell or source files.

`use Arithmetic` resolves `Arithmetic.dt` from the source directory, `-ModulePath`,
or the current directory. Imported modules contain declarations and tactics.
The compiler stores their Core IR in adjacent `.dtc` files for separate compilation.
It rebuilds a cache when the source, a dependency, or the compiler changes.
Cached terms pass kernel checks on load; final IL generation runs at link time.
Builds with host tactic libraries skip these caches.
DLL files are final program outputs and cannot be imported with `use`.

## Syntax notes

- Use bare names for global definitions, constructors and universe levels. Use `$` to bind locals and to refer to their values, including type parameters, pattern variables and proof hypotheses. PwshDT reads the syntax of the block. It does not read PowerShell variable values.
- Write `$x` for an inferred parameter, `(arg $x $y : Nat)` for typed parameters and `(implicit $A : Type)` for a leading implicit parameter. When you specify a result type, give each parameter a type. You can also write the full signature before a lambda, as in `let triple : arr Nat Nat = fn $x => ($x * 3)`.
- Use `arr A B` for a function type and `pi (arg $x : A) (B $x)` for a dependent function type. With Prelude, use `the` to specify an expression's type, as in `run the (List Nat) Nil`.
- Application associates to the left. Write `let compose $f $g $x = f (g $x)`. In a call with arguments, a bare function name resolves to the local binding first, then to the global definition. This also applies to type families. Keep `$` when passing the function as a value, as in `map $f $xs`.
- Use parentheses for operators and pipelines, as in `($x + 1)` and `($xs | reverse | head)`. Write pairs as `($x, $y)` and lists as `@($x, $y)`.
- Write the first branch after `{` and separate further branches with `|`, a newline or a semicolon. This applies to `match`, `fold`, `cases` and `induction`. Use `_` as a wildcard. Use `case` for a variable-led pattern or multiple columns, as in `match $x,$y { case Z Z => true | case _ _ => false }`.
- In proofs, write `intro $h` and `exact $h`. Use `attempt { ... }` to continue if a tactic fails. Goal patterns use `?A` for captures and `(arg $h : ?A)` for hypotheses. Use literal local names such as `'$h'` as keys in `New-DTTactic -Bindings`.
- Constructor names share a flat namespace. Prelude defines `Nil` and `Cons` for `List`.
- Use `check` for types and proofs. Use `run` for runtime values. Treat the host-visible `Fields` array as read-only because results can share nodes.
- `Get-DTVerdict` can check the proof resource in a compiled DLL without loading its code or source modules. Rebuild older DLLs for the `PwshDT/3` proof format.

## Module Layout

- `Core.psm1`, `Universes.ps1`, `Evaluation.ps1` - Terms, universe levels, and conversion
- `Kernel.ps1`, `Inductive.ps1` - Type checking, positivity, and structural recursion
- `Elaboration.ps1`, `Patterns.ps1`, `Tactic.ps1`, `Meta.ps1` - Elaboration, pattern matching, tactics, and host tactic extensions
- `Emit.psm1` - Erasure and .NET IL code generation
- `Prelude.ps1`, `Logic.ps1` - Standard data types, equality, quotients, and classical logic
- `Verdict.ps1` - Proof verification and axiom auditing (`Get-DTVerdict`)
- `PwshDT.psm1` - Parser and public exports (`Invoke-DT`, `Get-DTVerdict`, `New-DTTactic`, `Export-DTModule`)
- `Tests.ps1`, `Properties.ps1`, `Induction.ps1`, `ML.ps1`, `TacticTests.ps1`, `Comparator.ps1`, `ModuleTests.ps1` - Tests
