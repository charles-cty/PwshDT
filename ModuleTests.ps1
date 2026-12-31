Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'
$dir = [IO.Directory]::CreateTempSubdirectory().FullName
try {
    $base = Join-Path $dir Arithmetic.dll
    $lib = Join-Path $dir Double.dll
    $quote = New-DTTactic { intros; assumption }
    $null = Export-DTModule Arithmetic $base -Tactics @{ trivial = $quote } {
        type N : Type = { Z : N; S (arg $n : N) : N }
        let rec add $n $m = match $n { Z => $m | S $k => S (add $k $m) }
        let identity $x = $x
        tactic finish { trivial }
        tactic fromBase { exact Z }
        tactic quoteId { intro $p; exact $p }
        let helper (arg $P : Prop) : (arr $P $P) = { finish }
    }
    $null = Export-DTModule Double $lib -ModulePath $dir {
        use Arithmetic
        let twice (arg $n : N) = identity (add $n $n)
        let plusTwo = add 2
        let example (arg $P : Prop) : (arr $P $P) = { finish }
    }

    # Start with no dynamic types or delegates from the exporter.
    $child = {
        param($root, $dir)
        $ErrorActionPreference = 'Stop'
        Import-Module (Join-Path $root PwshDT.psm1)
        $results = Invoke-DT -ModulePath $dir {
            use Arithmetic
            use Double
            use Arithmetic
            let proof (arg $P : Prop) : (arr $P $P) = { finish }
            let shadow (arg $Z : Prop) : N = { fromBase }
            let quoted (arg $P : Prop) : (arr $P $P) = { quoteId }
            let increase (arg $n : N) = plusTwo (twice $n)
            run increase 1
            run match (twice 2) N { Z => Z | S $k => $k }
            run identity (add 1 1)
            run twice
        }
        if ($results[-1].Method.DeclaringType.Assembly.GetName().Name -cne 'Double') { throw 'Recompiled twice' }
        if ($results.Count -ne 4) { throw "Unexpected output count $($results.Count)" }
        $program = $results[-1].Method.DeclaringType
        if ($program.GetField('fast.in.add').FieldType -ne [Func[object,object,object]]) { throw 'Curried import' }
        if ($program.GetField('fast.in.identity').FieldType -ne [Func[object,object]]) { throw 'Unerased import' }
        if (!$program.Assembly.IsCollectible) { throw 'Pinned DLL' }
        if ($results[0].GetType().Assembly.GetName().Name -ne 'PwshDT.Linked') { throw 'DLL owns data' }
        $results[0..2] -join ' '
    }
    $out = @(& (Join-Path $PSHOME pwsh) -NoProfile -CommandWithArgs $child.ToString() $PSScriptRoot $dir)
    if ($LASTEXITCODE -or $out.Count -ne 1 -or $out[0] -cne '(S (S (S (S Z)))) (S (S (S Z))) (S (S Z))') {
        throw "Cross-process import failed $out"
    }

    function Assert-Report($status, $report) {
        if ($report -isnot [string] -or $report -cnotmatch "^Verdict  $status\b") { throw "$report" }
    }
    $spec = { theorem helper (arg $P : Prop) : (arr $P $P) }
    Assert-Report ACCEPTED (Get-DTVerdict $spec $lib)
    $stronger = { theorem helper (arg $P $Q : Prop) : (arr $P $Q $P) }
    Assert-Report REJECTED (Get-DTVerdict $stronger $base)
    $bridge = {
        let helper (arg $h : pi (arg $P : Prop) (arr $P $P)) (arg $P $Q : Prop) (arg $p : $P) (arg $q : $Q) : $P = $h $P $p
    }
    Assert-Report ACCEPTED (Get-DTVerdict $stronger $base -Bridge $bridge)

    # A compiled proof must check without loading the generator or its assembly.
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

    $null = Export-DTModule Answer $answer { type N : Type = {} }
    try {
        Invoke-DT -ModulePath $dir { use Answer; use Arithmetic }
        throw 'Accepted conflicting types'
    } catch { if ($_.Exception.Message -notmatch 'conflict N') { throw } }
    try {
        $null = Export-DTModule Arithmetic $answer -ModulePath $dir { use Double }
        throw 'Accepted a dependency cycle'
    } catch { if ($_.Exception.Message -notmatch 'Cyclic import') { throw } }

    $null = Export-DTModule Arithmetic $base { axiom fake : Prop }
    Assert-Report REJECTED (Get-DTVerdict $spec $lib)
    [IO.File]::WriteAllBytes($base, [byte[]](0,1,2))
    Assert-Report REJECTED (Get-DTVerdict $spec $base)

    # Vary only the signature in a complete identity proof.
    & (Get-Module PwshDT) {
        param($file)
        $p = New-Node Var P
        $h = New-Node Var h
        $params = @(@{ Variable = $p; Domain = New-Node Sort 0L }, @{ Variable = $h; Domain = $p })
        foreach ($kind in 'Valid','Meta','Var','Const','Sort','Lam') {
            $writer = [IO.BinaryWriter]::new([IO.MemoryStream]::new())
            $writer.Write('PwshDT/2')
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
    }
    $values = Invoke-DT -ModulePath $dir {
        use Answer
        run idU Nat (first Nat (Join Nat (Single Nat (Leaf Nat Z))))
        run copy (Node (Cons tip Nil))
    }
    if (($values -join ' ') -cne 'Z (Node (Cons (Node Nil) Nil))') { throw "Bad recursive layout $values" }
} finally {
    [IO.Directory]::Delete($dir, $true)
}
