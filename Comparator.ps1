# The caller fixes the targets and permitted premises. Never install a
# theorem from the challenge as an axiom in the candidate environment.
function Assert-Verdict($expected, $report) {
    if ($report -isnot [string] -or $report -cnotmatch "^Verdict  $expected\b") { throw "$report" }
}

$spec = {
    type P : Prop = { A : P }
    type Q : Prop = { B : Q }
    type Both : Prop = { Pair (arg $x : P) (arg $y : Q) : Both }
    theorem goal : P
}
$solution = { opaque goal : Both = Pair A B }
$bridge = { let goal (arg $h : Both) : P = match $h { Pair $x $y => $x } }
$report = Get-DTVerdict -Spec $spec -Solution $solution -Bridge $bridge
Assert-Verdict ACCEPTED $report
if ($report -notmatch 'Spec +P' -or $report -notmatch 'Submitted +Both' -or
    $report -notmatch 'Required axioms +0' -or $report -notmatch 'TCB') { throw $report }

Assert-Verdict REJECTED (Get-DTVerdict $spec $solution)
Assert-Verdict REJECTED (Get-DTVerdict $spec $solution -Bridge { let goal (arg $x : P) = Pair $x B })
$report = Get-DTVerdict $spec $solution -Bridge {
    axiom cheat : P
    opaque goal (arg $h : Both) : P = cheat
}
Assert-Verdict REJECTED $report
if ($report -notmatch 'cheat +P +\(used by Bridge\)') { throw $report }
Assert-Verdict REJECTED (Get-DTVerdict $spec { axiom goal : P })
Assert-Verdict REJECTED (Get-DTVerdict $spec { let goal : P = goal })
Assert-Verdict REJECTED (Get-DTVerdict $spec { let goal : P = _ })
Assert-Verdict REJECTED (Get-DTVerdict $spec { type P : Prop = { Fake : P }; let goal = Fake })
Assert-Verdict REJECTED (Get-DTVerdict $spec { let goal = A; run A })
Assert-Verdict REJECTED (Get-DTVerdict $spec { let goal = $(throw 'executed') })
Assert-Verdict ERROR (Get-DTVerdict { theorem impossible : Type } {})
Assert-Verdict ERROR (Get-DTVerdict $spec $solution -AllowedAxioms cheat)
Assert-Verdict ACCEPTED (Get-DTVerdict $spec { let goal : P = { constructor } })
Assert-Verdict REJECTED (Get-DTVerdict $spec { let goal : P = { autoProof } })
Assert-Verdict REJECTED (Get-DTVerdict $spec { let goal : P = { splice finish } })
Assert-Rejected 'Expected a declaration' { verdict goal }

# Opaque dependencies remain visible. A name in the policy must resolve
# to the original declaration, even when the proof instantiates a universe.
$spec = {
    universe u
    axiom P : Prop
    axiom unused : P
    axiom post (arg $A : Sort u) : P
    theorem first : P
    theorem second : P
}
$solution = { opaque first : P = post Type; let second = first }
Assert-Verdict REJECTED (Get-DTVerdict $spec $solution -AllowedAxioms P)
Assert-Verdict REJECTED (Get-DTVerdict $spec { let first = post Type } -AllowedAxioms P,post)
Assert-Verdict REJECTED (Get-DTVerdict $spec { axiom post : P; let first = post; let second = post } -AllowedAxioms P,post)
$report = Get-DTVerdict $spec $solution -AllowedAxioms P,post
Assert-Verdict ACCEPTED $report
if ($report -notmatch 'Required axioms +2' -or $report -match 'unused' -or
    $report -notmatch 'P +Prop +\(used by Spec, Solution\)') { throw $report }

$spec = { universe u; theorem id (arg $A : Sort u) (arg $x : $A) (arg $P : Prop) : (arr $P $P) }
Assert-Verdict ACCEPTED (Get-DTVerdict $spec {
    universe v
    opaque id (arg $B : Sort v) (arg $a : $B) (arg $Q : Prop) : (arr $Q $Q) = fn $h => $h
})
Assert-Verdict REJECTED (Get-DTVerdict $spec { let id (arg $A : Type) (arg $x : $A) (arg $P : Prop) : (arr $P $P) = fn $h => $h })

$report = Get-DTVerdict -AllowedAxioms propext,Classical.choice,Quot.sound -Spec {
    use Logic
    theorem excluded (arg $p : Prop) : (Or $p (Not $p))
} -Solution { opaque excluded = Classical.em }
Assert-Verdict ACCEPTED $report
if ($report -notmatch 'Required axioms +3' -or $report -notmatch '\[Logic\] Quot.sound') { throw $report }


$report = Get-DTVerdict -AllowedAxioms Quot.sound -Spec {
    use Logic
    universe u v
    theorem ext (arg $A : Sort u) (arg $B : arr $A (Sort v)) (arg $f : pi (arg $x : $A) (& $B $x)) (arg $g : pi (arg $x : $A) (& $B $x)) : (
        arr (pi (arg $x : $A) (Eq (& $B $x) (& $f $x) (& $g $x))) (Eq (pi (arg $x : $A) (& $B $x)) $f $g)
    )
} -Solution {
    universe i j
    opaque ext = at funext i j
}
Assert-Verdict ACCEPTED $report
if ($report -notmatch 'Required axioms +1' -or $report -notmatch '\[Logic\] Quot.sound') { throw $report }
