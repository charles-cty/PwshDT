Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'
$dir = [IO.Directory]::CreateTempSubdirectory().FullName
try {
    $base = Join-Path $dir Arithmetic.dt
    $double = Join-Path $dir Double.dt
    $main = Join-Path $dir Main.dt
    $lib = Join-Path $dir Main.dll
    $source = @'
type N : Type = { Z : N; S (arg $n : N) : N }
let rec add $n $m = match $n { Z => $m | S $k => S (add $k $m) }
let identity $x = $x
tactic finish { intros; assumption }
tactic fromBase { exact Z }
let helper (arg $P : Prop) : (arr $P $P) = { finish }
'@
    [IO.File]::WriteAllText($base, $source)
    [IO.File]::WriteAllText($double, @'
use Arithmetic
let twice (arg $n : N) = identity (add $n $n)
let plusTwo = add 2
let example (arg $P : Prop) : (arr $P $P) = { finish }
'@)
    [IO.File]::WriteAllText($main, @'
use Double
use Arithmetic
let proof (arg $P : Prop) : (arr $P $P) = { finish }
let shadow (arg $Z : Prop) : N = { fromBase }
let increase (arg $n : N) = plusTwo (twice $n)
run increase 1
run match (twice 2) N { Z => Z | S $k => $k }
run identity (add 1 1)
'@)
    $null = Export-DTModule Main $lib $main
    $cache = Join-Path $dir Double.dtc
    $stamp = [datetime]::new(2000, 1, 1, 0, 0, 0, [DateTimeKind]::Utc)
    [IO.File]::SetLastWriteTimeUtc($cache, $stamp)
    $null = Export-DTModule Main $lib $main
    if ([IO.File]::GetLastWriteTimeUtc($cache) -ne $stamp) { throw 'Recompiled unchanged module' }

    # Run only the final output and runtime config in a fresh directory.
    $output = [IO.Directory]::CreateDirectory((Join-Path $dir output)).FullName
    Copy-Item -LiteralPath $lib, ([IO.Path]::ChangeExtension($lib, '.runtimeconfig.json')) -Destination $output
    $out = @(& dotnet (Join-Path $output Main.dll))
    if ($LASTEXITCODE -or ($out -join ' ') -cne '(S (S (S (S Z)))) (S (S (S Z))) (S (S Z))') {
        throw "Standalone execution failed $out"
    }
    $values = Invoke-DT -ModulePath $dir { use Double; run twice 1 }
    if ("$values" -cne '(S (S Z))') { throw "Wrong cached result $values" }
    try {
        Invoke-DT -ModulePath $lib { use Main }
        throw 'Imported DLL as a source module'
    } catch { if ($_.Exception.Message -notmatch 'Unknown module Main') { throw } }

    function Assert-Report($status, $report) {
        if ($report -isnot [string] -or $report -cnotmatch "^Verdict  $status\b") { throw "$report" }
    }
    $spec = { theorem helper (arg $P : Prop) : (arr $P $P) }
    # The proof resource is complete even when its source modules are absent.
    Assert-Report ACCEPTED (Get-DTVerdict $spec (Join-Path $output Main.dll))
    $stronger = { theorem helper (arg $P $Q : Prop) : (arr $P $Q $P) }
    Assert-Report REJECTED (Get-DTVerdict $stronger $lib)
    $bridge = {
        let helper (arg $h : pi (arg $P : Prop) (arr $P $P)) (arg $P $Q : Prop) (arg $p : $P) (arg $q : $Q) : $P = $h $P $p
    }
    Assert-Report ACCEPTED (Get-DTVerdict $stronger $lib -Bridge $bridge)

    [IO.File]::WriteAllText($base, $source.Replace('Z => $m', 'Z => S $m'))
    $values = Invoke-DT -ModulePath $dir { use Double; run twice 1 }
    if ("$values" -cne '(S (S (S Z)))' -or [IO.File]::GetLastWriteTimeUtc($cache) -eq $stamp) {
        throw 'Stale transitive module cache'
    }
    [IO.File]::WriteAllText((Join-Path $dir Cycle.dt), 'use Cycle')
    try {
        Invoke-DT -ModulePath $dir { use Cycle }
        throw 'Accepted a dependency cycle'
    } catch { if ($_.Exception.Message -notmatch 'Cyclic import Cycle') { throw } }

    $answer = Join-Path $dir Answer.dll
    $null = Export-DTModule Answer $answer -Tactics @{ host = { New-DTTactic { intros; assumption } } } {
        opaque helper (arg $P : Prop) : (arr $P $P) = { host }
    }
    Assert-Report ACCEPTED (Get-DTVerdict $spec $answer)
    if ([AppDomain]::CurrentDomain.GetAssemblies().GetName().Name -ccontains 'Answer') {
        throw 'Verdict loaded executable code'
    }
    $null = Export-DTModule Answer $answer {
        axiom assume (arg $P : Prop) : $P
        opaque helper (arg $P : Prop) (arg $h : $P) : $P = assume $P
    }
    $report = Get-DTVerdict $spec $answer
    Assert-Report REJECTED $report
    if ($report -notmatch 'Unpermitted axioms  assume') { throw $report }
    Assert-Report REJECTED (Get-DTVerdict {
        axiom assume (arg $P : Prop) : $P
        theorem helper (arg $P : Prop) : (arr $P $P)
    } $answer -AllowedAxioms assume)

    [IO.File]::WriteAllBytes($answer, [byte[]](0,1,2))
    Assert-Report REJECTED (Get-DTVerdict $spec $answer)

    # Vary only the signature in a complete identity proof.
    & (Get-Module PwshDT) {
        param($file)
        $p = New-Node Var P
        $h = New-Node Var h
        $params = @(@{ Variable = $p; Domain = New-Node Sort 0L }, @{ Variable = $h; Domain = $p })
        foreach ($kind in 'Valid','Meta','Var','Const','Sort','Lam') {
            $writer = [IO.BinaryWriter]::new([IO.MemoryStream]::new())
            $writer.Write('PwshDT/3')
            $writer.Write('Bad')
            $writer.Write([uint16]0)
            $writer.Write('Def')
            $writer.Write([uint16]0)
            $writer.Write('helper')
            $writer.Write(0)
            if ($kind -ne 'Valid') { $writer.Write($kind) }
            $reason = switch ($kind) {
                Valid { Write-Term (New-Abstraction Pi $params $p) }
                Meta { 'Invalid Core tag' }
                Var { $writer.Write([uint16]0); 'Invalid variable index' }
                Const { $writer.Write('unknown'); 'Unknown declaration unknown' }
                Sort { $writer.Write('param'); $writer.Write([uint16]0); 'Invalid universe index' }
                Lam { $writer.Write('!'); 'Invalid binder name' }
            }
            $writer.Write($false)
            Write-Term (New-Abstraction Lam $params $h)
            $writer.Write('End')
            $writer.Write([uint16]0)
            Save-CoreModule @{} @() Bad ($writer.BaseStream.ToArray()) $file
            $report = Get-DTVerdict { theorem helper (arg $P : Prop) : (arr $P $P) } $file
            $pattern = $reason ? "^Verdict  REJECTED\s+Solution  $reason" : '^Verdict  ACCEPTED\b'
            if ($report -isnot [string] -or $report -cnotmatch $pattern) { throw "$kind $report" }
        }
    } $answer

    $null = Export-DTModule Answer $answer {
        use Logic
        universe u v
        opaque Keys = funext
        opaque em = Classical.em
        noncomputable let choice = at Classical.choice u
    }
    $logicSpec = {
        use Logic
        universe i j
        theorem Keys (arg $A : Sort i) (arg $B : arr $A (Sort j)) (arg $f : pi (arg $x : $A) (& $B $x)) (arg $g : pi (arg $x : $A) (& $B $x)) : (
            arr (pi (arg $x : $A) (Eq (& $B $x) (& $f $x) (& $g $x))) (Eq (pi (arg $x : $A) (& $B $x)) $f $g)
        )
        theorem em (arg $p : Prop) : (Or $p (Not $p))
    }
    $report = Get-DTVerdict $logicSpec $answer -AllowedAxioms Quot.sound,Classical.choice,propext
    Assert-Report ACCEPTED $report
    if ($report -notmatch 'Required axioms +3') { throw $report }

    $null = Export-DTModule Answer $answer {
        use Prelude
        universe u v
        let idU (arg $A : Sort u) (arg $x : $A) = let $y = $x in (& (fn (arg $x : $A) => $y) $x)
        let forallU (arg $A : Sort u) (arg $P : arr $A (Sort v)) = pi (arg $x : $A) (& $P $x)
        mutual {
            type T (arg $A : Type u) : (Type u) = { Leaf (arg $x : $A) : (T $A); Join (arg $p : F $A) : (T $A) }
            type F (arg $A : Type u) : (Type u) = { Single (arg $t : T $A) : (F $A) }
        }
        let first (arg $A : Type u) (arg $t : T $A) : $A = fold $t { Leaf $a => $a | Join $f $ih => $ih | Single $t $ih => $ih }
        type Tree : Type = { Node (arg $xs : List Tree) : Tree }
        let tip = Node Nil
        let copy (arg $t : Tree) : Tree = fold $t (motives { Tree $x => Tree | List $xs => List Tree }) {
            Node $xs $ys => Node $ys
          | Nil => Nil
          | Cons $h $tail $i $j => Cons $i $j
        }
        run idU Nat (first Nat (Join Nat (Single Nat (Leaf Nat Z))))
        run copy (Node (Cons tip Nil))
    }
    $out = @(& dotnet $answer)
    if ($LASTEXITCODE -or ($out -join ' ') -cne 'Z (Node (Cons (Node Nil) Nil))') { throw "Bad recursive layout $out" }
} finally {
    [IO.Directory]::Delete($dir, $true)
}
