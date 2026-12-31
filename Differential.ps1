# Pass -Lean to Tests.ps1 to also check each judgement with a local Lean 4.
function Compare-Lean($program, $reference, $reject = $null) {
    if ($reject) { Assert-Rejected $reject $program }
    else { $null = Invoke-DT $program }
    if (!$Lean) { return }
    $PSNativeCommandUseErrorActionPreference = $false
    $log = $reference | & $Lean --stdin 2>&1
    if ($LASTEXITCODE -ne [int][bool]$reject -or
        ($reject -and !($log -match 'error: (Type mismatch|Tactic .*failed)'))) {
        throw "Lean disagrees on $reference`n$log"
    }
}

Compare-Lean {
    type P : Prop = { L : P; R : P }
    type F : (arr P Type) = { C : (F L) }
    let t : (F R) = C
    type E (A Type) (x A) : (arr A Prop) = { Refl : (E A x x) }
    let irr (Q Prop) (p Q) (q Q) (g (arr Q Prop)) : (E Prop (g p) (g q)) = { rfl }
    let eta (A Type) (B (arr A Type)) (f (pi (x A) (B x))) : (E (pi (x A) (B x)) f (fn x => (f x))) = { rfl }
} @'
inductive P : Prop where | l | r
inductive F : P → Type where | c : F P.l
example : F P.r := F.c
example (Q : Prop) (p q : Q) (g : Q → Prop) : g p = g q := rfl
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
    type N : Type = { Z : N }
    type E (x N) : (arr N Prop) = { Refl : (E x x) }
    let cast (a N) (b N) (p (E a b)) : N = (match p N { Refl => Z })
    let k (x N) (f (arr N (E x x))) : (E (cast x x (f x)) Z) = { rfl }
} @'
def transport (a b : Nat) (p : a = b) := Eq.rec (motive := fun _ _ => Nat) 0 p
example (x : Nat) (f : Nat → x = x) : transport x x (f x) = 0 := rfl
'@

Compare-Lean {
    type N : Type = { Z : N; S (n N) : N }
    type E (x N) : (arr N Prop) = { Refl : (E x x) }
    let bad (x N) (y N) (p (E x y)) : (E (match p N { Refl => Z }) Z) = { rfl }
} @'
example (x y : Nat) (p : x = y) : Eq.rec (motive := fun _ _ => Nat) 0 p = 0 := rfl
'@ 'Type mismatch'
