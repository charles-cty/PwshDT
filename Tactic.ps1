# A sequence holds native syntax. Resolve its arguments only when the
# step runs, after preceding introductions have extended the scope.
function Read-Steps($block) {
    foreach ($words in @(Read-Commands $block -Tactic)) {
        @{ Op = 'Call'; Words = $words }
    }
}

function New-Goal($target, $scope, $names) {
    $hole = New-Hole @($scope.Keys)
    $pending.Add(@{ Hole = $hole; Target = $target; Scope = $scope; Names = $names; Definitions = $definitions })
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
            $choices.Push(@{
                Work = $state.Work; Goals = $state.Goals
                Mark = $trail.Count; Uses = $uses.Count
            })
        }
    }
}

function Invoke-Step($step) {
    $words = $step.Words
    $site.Current = $words[0].Extent
    $op = $site.Current.Text
    $n = $words.Count - 1
    $goals = @($state.Goals.Where({ !$_.Hole.Data.Solution }))
    $state.Goals = $goals
    if ($op -cin 'first','choose','once','try','repeat','progress','focus','solve','all_goals') {
        if (!$n -or ($n -gt 1 -and $op -cnotin 'choose','first')) { throw "Invalid block count for $op" }
        $blocks = @(foreach ($arg in $words[1..$n]) {
            if ($arg -isnot [ScriptBlockExpressionAst]) { throw "Expected a block for $op" }
            @{ Steps = @(Read-Steps $arg.ScriptBlock) }
        })
        $body = $blocks[0].Steps
        switch ($op) {
            { $_ -in 'choose','first','once' } { return Start-Choice $blocks ($op -ne 'choose') }
            { $_ -in 'try','repeat','progress' } {
                if ($op -ne 'try') { $body += @{ Op = 'Progress'; Before = $goals } }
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
        $state.Work = @(@{ Op = 'Focus'; Goal = $goals[0]; Steps = $body; Solve = $op -eq 'solve' }) + $state.Work
        return
    }
    if (!$goals.Count) { throw [ProofFailure]::new('No goals') }
    $current = $goals[0]
    $scope = $current.Scope
    $definitions = $current.Definitions
    $names = $current.Names.Clone()
    $target = $current.Target
    $pending = [Collections.Generic.List[object]]::new()
    $proof = switch -CaseSensitive ($op) {
        fail { throw [ProofFailure]::new('Tactic failed') }
        intro {
            if ($n -gt 1) { throw 'Expected intro or intro name' }
            $pi = Get-Head $target
            if ($n) {
                $binder = Read-Binders Lam @($words[1]) $names
                $x = $binder.Variable
            } else {
                $name = 'h'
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
        exact {
            if ($n -ne 1) { throw 'Expected exact term' }
            (Expand-Term (Read-Expression $words[1] $names) $scope $target).Term
        }
        rfl {
            if ($n) { throw 'Expected rfl' }
            $refl = Expand-Reflexivity $target
            Assert-Equal (Get-TermType $refl $scope) $target -Solve
            $refl
        }
        default { throw "Unknown tactic $op" }
    }
    Set-Hole $current.Hole.Data Solution $proof
    $state.Goals = $pending.ToArray() + @($goals | Select-Object -Skip 1)
}

function Invoke-Proof($script, $scope, $goal) {
    $trail ??= [Collections.Generic.Stack[object]]::new()
    $choices = [Collections.Generic.Stack[object]]::new()
    $pending = [Collections.Generic.List[object]]::new()
    $goal ??= New-Hole @($scope.Keys) $true
    $root = New-Goal $goal $scope $script.Names
    $state = @{ Work = $script.Steps; Goals = $pending.ToArray() }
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
            $state.Work = @($state.Work | Select-Object -Skip 1)
            switch ($step.Op) {
                Call { Invoke-Step $step }
                Cut { while ($choices.Count -gt $step.Depth) { $null = $choices.Pop() } }
                Progress {
                    if ($state.Goals.Count -eq $step.Before.Count -and
                        !($state.Goals | Where-Object { $_ -notin $step.Before })) {
                        throw [ProofFailure]::new('No progress')
                    }
                }
                Focus {
                    if ($step.Goal.Hole.Data.Solution) { break }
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
                    $state.Goals = $step.Before + $state.Goals + $step.After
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
