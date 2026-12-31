# Pass -Lean to Tests.ps1 to also check each judgement with a local Lean 4.
function Compare-Lean($program, $reference, $reject = $null) {
    if ($reject) { Assert-Rejected $reject $program }
    else { & (Get-Module PwshDT) $compareData $program }
    if (!$Lean) { return }
    $PSNativeCommandUseErrorActionPreference = $false
    $log = $reference | & $Lean --stdin 2>&1
    if ($LASTEXITCODE -ne [int][bool]$reject -or
        ($reject -and !($log -match 'error: (Type mismatch|Tactic .*failed)'))) {
        throw "Lean disagrees on $reference`n$log"
    }
}

# Compare the same checked term under NbE and the JIT. Reconstruct
# the fields from the declaration, independently of the IL slot map.
$compareData = {
    param($program)
    $world = @{}
    $scope = $definitions = @{}
    function Assert-Data($value, $runtime) {
        $app = Get-Spine $value
        $ctor = $world[$app.Head.Data]
        if ($ctor.Tag -ne $runtime.Tag -or $app.Head.Data.Name -cne $runtime.Name) {
            throw "Wrong constructor for $value"
        }
        $slot = 0
        $type = $ctor.Type
        for ($i = 0; $i -lt $app.Arguments.Count; $i++) {
            $field = $app.Arguments[$i]
            if ($i -ge $ctor.Offset -and !(Test-Logical $type.Kids[0] @{})) {
                Assert-Data $field $runtime.Fields[$slot++]
            }
            $type = $type.Open((ConvertTo-Term $field))
        }
        if ($slot -ne $runtime.Fields.Count) { throw "Wrong layout for $value" }
    }

    $entries = Read-Program $program $world
    $results = @(Invoke-Core $entries $world)
    if ($entries.Count -ne $results.Count) { throw 'Missing JIT result' }
    for ($i = 0; $i -lt $entries.Count; $i++) {
        Assert-Data (Get-Value $entries[$i].Term) $results[$i]
    }
}

Compare-Lean {
    type P : Prop = { L : P; R : P }
    type F : (arr P Type) = { C : (F L) }
    let t : (F R) = C
    run t
    type E (A Type) (x A) : (arr A Prop) = { Refl : (E A x x) }
    let irr (Q Prop) (p Q) (q Q) (g (arr Q Prop)) : (E Prop (g p) (g q)) = { rfl }
    let higher (Q Prop) (q Q) (g (arr (arr Q Q) Prop)) : (E Prop (g (fn x => x)) (g (fn x => q))) = { rfl }
    let eta (A Type) (B (arr A Type)) (f (pi (x A) (B x))) : (E (pi (x A) (B x)) f (fn x => (f x))) = { rfl }
} @'
inductive P : Prop where | l | r
inductive F : P → Type where | c : F P.l
example : F P.r := F.c
example (Q : Prop) (p q : Q) (g : Q → Prop) : g p = g q := rfl
example (Q : Prop) (q : Q) (g : (Q → Q) → Prop) : g id = g (fun _ => q) := rfl
example (A : Type) (B : A → Type) (f : ∀ x, B x) : f = fun x => f x := rfl
'@

Compare-Lean {
    type T : Prop = { H : T }
    type F : Prop = {}
    type E (x Prop) : (arr Prop Prop) = { Refl : (E x x) }
    let bad : (E T F) = { rfl }
} 'example : True = False := rfl' 'Type mismatch'

Compare-Lean {
    type N : Type = { Z : N; S (n N) : N }
    type E (x (arr N N)) : (arr (arr N N) Prop) = { Refl : (E x x) }
    let bad (f (arr N N)) : (E f (fn x => (f Z))) = { rfl }
} 'example (f : Nat → Nat) : f = (fun _ => f 0) := rfl' 'Type mismatch'

Compare-Lean {
    type N : Type = { Z : N; S (n N) : N }
    type E (x N) : (arr N Prop) = { Refl : (E x x) }
    let cast (a N) (b N) (p (E a b)) : N = (match p N { Refl => a })
    let k (x N) (f (arr N (E x x))) : (E (cast x x (f x)) x) = { rfl }
    run (cast 2 2 (Refl 2))
} @'
def transport (a b : Nat) (p : a = b) := Eq.rec (motive := fun _ _ => Nat) a p
example (x : Nat) (f : Nat → x = x) : transport x x (f x) = x := rfl
'@

Compare-Lean {
    type N : Type = { Z : N; S (n N) : N }
    type E (x N) : (arr N Prop) = { Refl : (E x x) }
    let bad (x N) (y N) (p (E x y)) : (E (match p N { Refl => Z }) Z) = { rfl }
} @'
example (x y : Nat) (p : x = y) : Eq.rec (motive := fun _ _ => Nat) 0 p = 0 := rfl
'@ 'Type mismatch'

Compare-Lean {
    type N : Type = { Z : N; S (n N) : N }
    type P : Prop = { H : P }
    type Both : Prop = { Mk (p P) (q P) : Both }
    type Pack : (arr N N Prop) = { Intro (p P) (n N) (m N) : (Pack m n) }
    type Wrapped : (Type 1) = { Wrap (A Type) (p P) (v A) : Wrapped }
    type T : Type = { Tip (p P) : T; Node (p P) (n N) (t T) : T }
    let read (x N) (p (Pack Z (S x))) : N = (match p { Intro h n m => n })
    let depth (t T) : N = (fold t { Tip p => Z; Node p n child ih => (S ih) })
    let tree = (Node H Z (Node H 1 (Tip H)))
    let apply (A Type) (f (arr A N)) (x A) = (f x)
    run (Wrap N H 1)
    run (apply Prop (fn p => Z) P)
    run tree
    run (depth tree)
    run (read 1 (Intro H 2 Z))
    run (match (Mk H H) N { Mk p q => 1 })
    run (match (Intro H 1 2) N { Intro p n m => m })
} @'
inductive Both : Prop where | mk (p q : True)
inductive Pack : Nat → Nat → Prop where | intro (p : True) (n m : Nat) : Pack m n
noncomputable example (p : Both) : Nat := Both.rec (motive := fun _ => Nat) (fun _ _ => 0) p
noncomputable example (x y : Nat) (p : Pack x y) : Nat :=
  Pack.rec (motive := fun _ _ _ => Nat) (fun _ n _ => n) p
'@

Compare-Lean {
    type N : Type = { Z : N; S (n N) : N }
    type Pick : (arr N Prop) = { Intro (x N) : (Pick (S x)) }
    let bad (n N) (p (Pick n)) : N = (match p { Intro x => x })
} @'
inductive Pick : Nat → Prop where | intro (x : Nat) : Pick (x+1)
noncomputable example (n : Nat) (p : Pick n) : Nat :=
  Pick.rec (motive := fun _ _ => Nat) (fun x => x) p
'@ 'Cannot eliminate'

Compare-Lean {
    type N : Type = { Z : N }
    type E (x N) : (arr N Prop) = { Refl : (E x x) }
    type P : Prop = { H : P }
    type Only : Prop = { Mk (p P) : Only }
    let bad (p Only) : (E (match p N { Mk h => Z }) Z) = { rfl }
} @'
inductive Only : Prop where | mk (p : True)
example (p : Only) : Only.rec (motive := fun _ => Nat) (fun _ => 0) p = 0 := rfl
'@ 'Type mismatch'
