# A sequence holds native syntax. Resolve its arguments only when the
# step runs, after preceding introductions have extended the scope.
function Read-Steps($block) {
    foreach ($words in @(Read-Commands $block)) {
        if ($words[0].Extent.Text -ceq 'intros' -and $words.Count -gt 1) {
            foreach ($word in $words[1..($words.Count - 1)]) {
                @{ Op = 'Call'; Action = 'intro'; Words = @($words[0], $word) }
            }
        } else { @{ Op = 'Call'; Words = $words } }
    }
}

# Each pending hole keeps its own context. A branch can resume after
# elaboration has left the binder that introduced its variables.
function New-Goal($target, $scope, $names) {
    $hole = New-Hole @($scope.Keys)
    $pending.Add(@{
        Hole = $hole; Target = $target
        Scope = $scope; Names = $names; Definitions = $definitions
    })
    $hole
}

# A choice saves the remaining computation too. Failure after a successful
# step can then resume the next alternative with the original continuation.
function Start-Choice($branches, $commit = $false) {
    if (!$branches.Count) { throw [ProofFailure]::new('No alternatives') }
    $rest = $state.Work
    if ($commit) { $rest = @(@{ Op = 'Cut'; Depth = $choices.Count }) + $rest }
    for ($i = $branches.Count - 1; $i -ge 0; $i--) {
        $state.Work = @($branches[$i].Steps) + $rest
        if ($i) {
            $state.Mark = $trail.Count
            $state.Uses = $uses.Count
            $choices.Push($state.Clone())
        }
    }
}

# Apply just enough arguments to leave the target telescope. Unification
# can solve earlier arguments, including the indices of later premises.
function Expand-Application($term) {
    $fn = Expand-Term $term $scope -instanceHint $target
    $type = Get-Head $fn.Type
    $result = $fn.Term
    $count = (Get-Telescope $type).Binders.Length - (Get-Telescope (Get-Head $target)).Binders.Length
    for ($i = 0; $i -lt $count; $i++) {
        $arg = New-Goal $type.Kids[0] $scope $names
        $result = New-Application $result $arg
        $type = $type.Open($arg)
    }
    Assert-Equal $type $target -Solve
    $result
}

function Invoke-Control($op, $goals) {
    if (!$n -or ($n -gt 1 -and $op -cnotin 'choose','first')) { throw "Invalid block count for $op" }
    $blocks = @(foreach ($arg in $words[1..$n]) {
        if ($arg -isnot [ScriptBlockExpressionAst]) { throw "Expected a block for $op" }
        @{ Steps = @(Read-Steps $arg.ScriptBlock) }
    })
    $body = $blocks[0].Steps
    switch ($op) {
        { $_ -in 'choose','first','once' } { return Start-Choice $blocks ($op -ne 'choose') }
        { $_ -in 'attempt','repeat','progress' } {
            if ($op -ne 'attempt') { $body += @{ Op = 'Progress'; Before = $goals } }
            if ($op -eq 'progress') { $state.Work = $body + $state.Work; return }
            if ($op -eq 'repeat') {
                $body += @{ Op = 'Cut'; Depth = $choices.Count }, $step
                return Start-Choice @(@{ Steps = $body }, @{ Steps = @() })
            }
            return Start-Choice @(@{ Steps = $body }, @{ Steps = @() }) $true
        }
        all_goals {
            for ($i = $goals.Count - 1; $i -ge 0; $i--) {
                $state.Work = @(@{ Op = 'Focus'; Goal = $goals[$i]; Steps = $body }) + $state.Work
            }
            return
        }
    }
    if (!$goals.Count) { throw [ProofFailure]::new('No goals') }
    $task = @{ Op = 'Focus'; Goal = $goals[0]; Steps = $body; Solve = $op -eq 'solve' }
    $state.Work = @($task) + $state.Work
}

function Start-Candidates($op) {
    if ($n) { throw "Unexpected argument to $op" }
    $candidates = if ($op -eq 'assumption') {
        foreach ($hyp in Get-Hypotheses $scope) { $hyp.Variable }
    } else {
        $plan = Get-Elimination $target
        foreach ($ctor in $plan.Info.Constructors) { New-Application $ctor.Ref $plan.Params }
    }
    $action = $op -eq 'assumption' ? 'exact' : 'apply'
    $branches = @(foreach ($candidate in $candidates) {
        @{ Steps = @(@{ Op = 'Call'; Words = @($words[0], $candidate); Action = $action }) }
    })
    return Start-Choice $branches $true
}

function Expand-Intro {
    if ($n -gt 1) { throw 'Expected intro or intro name' }
    $pi = Get-Head $target
    if ($n) {
        $binder = Read-Binders Lam @($words[1]) $names
        if ($binder -is [array]) { throw 'Expected one intro variable' }
        $x = $binder.Variable
    } else {
        $name = '$h'
        while ($names[$name]) { $name += '1' }
        $x = $names[$name] = New-Node Var $name
    }
    if ($pi.Kind -eq 'Meta') {
        $domain = New-Hole @($scope.Keys) $true
        $pi = New-Node Pi $x @($domain, (New-Hole (@($scope.Keys) + $x) $true))
        Resolve-Equation (Get-Head $target) $pi
    }
    if ($pi.Kind -ne 'Pi') { throw [ProofFailure]::new("Cannot introduce $target") }
    $domain = $pi.Kids[0]
    if ($n -and $binder.Domain.Kind -ne 'Hole') {
        Assert-Equal (Expand-Term $binder.Domain $scope).Term $domain -Solve
    }
    $next = New-Goal ($pi.Open($x)) (Add-Local $scope $x $domain) $names
    New-Node Lam $x @($domain, $next)
}

function Invoke-Step($step) {
    $words = $step.Words
    $site.Current = $words[0].Extent
    $op = $step['Action'] ?? $site.Current.Text
    $n = $words.Count - 1
    $goals = $state.Goals
    if ($op -cin 'first','choose','once','attempt','repeat','progress','focus','solve','all_goals') {
        return Invoke-Control $op $goals
    }
    if (!$goals.Count) { throw [ProofFailure]::new('No goals') }
    $current = $goals[0]
    $scope = $current.Scope
    $definitions = $current.Definitions
    $names = $current.Names.Clone()
    $target = $current.Target
    $captures = $state.Captures
    $pending = [Collections.Generic.List[object]]::new()
    if ($step.ContainsKey('Tests')) { return Select-Hypothesis }
    if ($op -cin 'match','lazymatch','multimatch') {
        return Start-Choice @(Read-Rules) ($op -eq 'match')
    }
    if ($op -cin 'assumption','constructor') {
        return Start-Candidates $op
    }
    $proof = switch -CaseSensitive ($op) {
        fail { throw [ProofFailure]::new('Tactic failed') }
        intros {
            if ((Get-Head $target).Kind -eq 'Pi') {
                $state.Work = @(@{ Op = 'Call'; Action = 'intro'; Words = $words }, $step) + $state.Work
            }
            return
        }
        intro { Expand-Intro }
        { $_ -cin 'exact','apply','refine' } {
            if (!$n) { throw "Expected $op term" }
            $refining = $op -eq 'refine'
            $term = Read-Form $words[1..$n] $names
            if ($term.Kind -eq 'Goal') { return }
            if ($op -eq 'apply') { Expand-Application $term }
            else {
                $body = (Expand-Term $term $scope $target).Term
                if (!$refining -and (Get-Holes ($body.Copy(@{}, $false)) $false)) {
                    throw [ProofFailure]::new('Unsolved hole in exact')
                }
                $body
            }
        }
        { $_ -cin 'cases','induction' } {
            if (!$n) { throw "Expected a term for $op" }
            $case = Read-Case $words $names
            $scripts = [Collections.Generic.List[object]]::new()
            $result = Expand-Term $case $scope $target
            $state.Work = $scripts.ToArray() + $state.Work
            $result.Term
        }
        rfl {
            if ($n) { throw 'Expected rfl' }
            $refl = Expand-Reflexivity $target
            Assert-Equal (Get-TermType $refl $scope) $target -Solve
            $refl
        }
        splice {
            if ($n -ne 1) { throw 'Expected splice name' }
            $syntax = $Tactics[$words[1].Extent.Text]
            if ($syntax -isnot [Tactic]) { throw 'Expected quoted tactic' }
            return Add-Computation $syntax
        }
        default {
            $arguments = @($words | Select-Object -Skip 1)
            return Invoke-Extension $Tactics[$op] $arguments
        }
    }
    $state.Value = if ($op -eq 'intro') { $proof.Data } else { $proof }
    Set-Hole $current.Hole.Data Solution $proof
    $remaining = $pending.ToArray() + @($goals | Select-Object -Skip 1)
    $state.Goals = @($remaining.Where({ !$_.Hole.Data.Solution }))
}

function Test-Progress($before, $after) {
    if ($before.Count -ne $after.Count) { return $true }
    for ($i = 0; $i -lt $before.Count; $i++) {
        $a = $before[$i]
        $b = $after[$i]
        if ($a.Scope -ne $b.Scope) { return $true }
        $scope = $a.Scope
        $definitions = $a.Definitions
        if (!(Test-Conversion (Get-Value $a.Target) (Get-Value $b.Target))) { return $true }
    }
    $false
}

function Invoke-Proof($script, $scope, $goal) {
    $trail ??= [Collections.Generic.Stack[object]]::new()
    $choices = [Collections.Generic.Stack[object]]::new()
    $scripts = $null
    $refining = $false
    $pending = [Collections.Generic.List[object]]::new()
    $goal ??= New-Hole @($scope.Keys) $true
    $root = New-Goal $goal $scope $script.Names
    $state = @{ Work = $script.Steps; Goals = $pending.ToArray(); Captures = $captures; Value = $null }
    # Work and goal arrays are replaced on each transition. Checkpoints
    # share them, while the trail protects mutable cells. Fuel never resets.
    $fuel = 10000
    while ($true) {
        if (--$fuel -lt 0) { throw 'Proof search budget exhausted' }
        try {
            if (!$state.Work.Count) {
                foreach ($g in $state.Goals) {
                    if (!$g.Hole.Data.Solution) { throw [ProofFailure]::new("Unsolved goal $($g.Target)") }
                }
                return @{ Term = $root; Type = $goal }
            }
            $step = $state.Work[0]
            $state.Work = $state.Work.Count -gt 1 ? $state.Work[1..($state.Work.Count - 1)] : @()
            switch ($step.Op) {
                Call { Invoke-Step $step }
                Then { Add-Computation (& $step.Run $state.Value) }
                Bind {
                    if (!$state.Goals.Count) { throw [ProofFailure]::new('No goals') }
                    $end = @{ Op = 'Restore'; Captures = $state.Captures }
                    $state.Captures = $state.Captures.Clone()
                    foreach ($key in $step.Values.psbase.Keys) {
                        $outerName = $state.Goals[0].Names[$key]
                        if ($step['Global'] -and $outerName -eq $step.Values[$key]) { continue }
                        $state.Captures[$key] = @{ Outer = $outerName; Term = $step.Values[$key]; Global = $step['Global'] }
                    }
                    $state.Work = $step.Steps + $end + $state.Work
                }
                Restore { $state.Captures = $step.Captures }
                Cut { while ($choices.Count -gt $step.Depth) { $null = $choices.Pop() } }
                Progress {
                    if (!(Test-Progress $step.Before $state.Goals)) { throw [ProofFailure]::new('No progress') }
                }
                Focus {
                    if ($step.Goal.Hole.Data.Solution) { break }
                    # Keep sibling goals out of the focused computation.
                    $i = [array]::IndexOf($state.Goals, $step.Goal)
                    $join = @{
                        Op = 'Join'; Solve = $step['Solve']
                        Before = @($state.Goals | Select-Object -First $i)
                        After = @($state.Goals | Select-Object -Skip ($i + 1))
                    }
                    $state.Goals = @($step.Goal)
                    $state.Work = $step.Steps + $join + $state.Work
                }
                Join {
                    if ($step.Solve -and $state.Goals.Count) { throw [ProofFailure]::new('Unsolved goals') }
                    $joined = $step.Before + $state.Goals + $step.After
                    $state.Goals = @($joined.Where({ !$_.Hole.Data.Solution }))
                }
            }
        } catch [ProofFailure] {
            if (!$choices.Count) { throw }
            $state = $choices.Pop()
            Undo-Search $state.Mark
            $uses.RemoveRange($state.Uses, $uses.Count - $state.Uses)
        }
    }
}
