#requires -Version 7.5
using namespace System.Management.Automation.Language
using module ./Core.psm1
using module ./Emit.psm1
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

. "$PSScriptRoot/Universes.ps1"
. "$PSScriptRoot/Evaluation.ps1"
. "$PSScriptRoot/Kernel.ps1"
. "$PSScriptRoot/Inductive.ps1"
. "$PSScriptRoot/Elaboration.ps1"
. "$PSScriptRoot/Patterns.ps1"
. "$PSScriptRoot/Tactic.ps1"
. "$PSScriptRoot/Meta.ps1"
. "$PSScriptRoot/Codec.ps1"
. "$PSScriptRoot/Prelude.ps1"
. "$PSScriptRoot/Logic.ps1"
. "$PSScriptRoot/Verdict.ps1"

# This optional library uses the same elaborator and kernel as the program.
# The two levels of wfFix describe the input and result sorts, respectively.
$wellFounded = {
    universe wfA wfB
    type Acc (A (Sort wfA)) (r (arr A A Prop)) : (arr A Prop) = {
        AccIntro (x A) (step (pi (y A) (arr (r y x) (Acc A r y)))) : (Acc A r x)
    }
    let WellFounded (A (Sort wfA)) (r (arr A A Prop)) = (pi (x A) (Acc A r x))
    let wfStep (A (Sort wfA)) (r (arr A A Prop)) (B (arr A (Sort wfB))) = (
        pi (x A) (arr (pi (y A) (arr (r y x) (B y))) (B x))
    )
    let wfFix (A (Sort wfA)) (r (arr A A Prop)) (wf (WellFounded A r)) = (
        fn (B (arr A (Sort wfB))) (f (wfStep A r B)) (x A) => (
            fold (wf x) (returns z p => (B z)) { AccIntro n step ih => (f n ih) }
        )
    )
}

function Read-Source($block) {
    foreach ($line in @(Read-Commands $block)) {
        if ($line.Count -eq 2 -and $line[0].Extent.Text -ceq 'use' -and $line[1].Extent.Text -ceq 'WellFounded') {
            Read-Commands $wellFounded.Ast
        } else { ,$line }
    }
}

# Keep the native AST and extents up to elaboration. Never invoke a user block.
function Read-Commands([ScriptBlockAst] $block) {
    if ($block.ParamBlock -or $block.BeginBlock -or $block.ProcessBlock -or
        $block.CleanBlock -or $block.DynamicParamBlock -or $block.UsingStatements.Count -or
        !$block.EndBlock.Unnamed -or $block.EndBlock.Traps) { throw 'Expected a command block' }
    foreach ($statement in $block.EndBlock.Statements) { Read-Words $statement }
}

function Read-Words($pipeline) {
    if ($pipeline -isnot [PipelineAst] -or $pipeline.PipelineElements.Count -ne 1 -or
        $pipeline.Background) { throw "Expected one command at $pipeline" }
    $command = $pipeline.PipelineElements[0]
    if ($command -isnot [CommandAst] -or $command.Redirections.Count -or
        $command.InvocationOperator -ne 'Unknown') { throw "Unsupported command $command" }
    return ,$command.CommandElements
}

function Assert-Name($name) {
    if ($name -cnotmatch '\A[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*\z' -or
        $name -cin 'Prop','Type','Sort','at','fn','pi','arr','let','match','fold','returns') {
        throw "Invalid name $name"
    }
}

# Leading (implicit name type) parameters are inserted at use sites.
function Read-Binders($kind, $binders, $locals, $header = $null) {
    $position = 0
    foreach ($binder in $binders) {
        if ($binder -is [ParenExpressionAst]) {
            $pair = Read-Words $binder.Pipeline
            if ($pair.Count -eq 3 -and $pair[0].Extent.Text -ceq 'implicit') {
                if (!$header -or $position -ne $header.Omitted) { throw 'Expected leading implicit parameters' }
                $header.Omitted++
                $pair = $pair[1..2]
            }
            if ($pair.Count -ne 2) { throw 'Expected (name type)' }
            $name = $pair[0].Extent.Text
            $type = Read-Expression $pair[1] $locals
        } elseif ($kind -eq 'Lam') {
            $name = $binder.Extent.Text
            $type = New-Node Hole $null
        } else { throw 'Expected a typed binder (name type)' }
        $position++
        $var = New-Node Var $name
        if ($name -ne '_' -or $kind -ne 'Lam') {
            Assert-Name $name
            $locals[$name] = $var
        }
        @{ Variable = $var; Domain = $type }
    }
}

function Read-Abstraction($kind, $binders, $body, $names) {
    $locals = $names.Clone()
    if ($kind -eq 'arr') {
        $nodes = @(foreach ($domain in $binders) {
            @{ Variable = New-Node Var _; Domain = Read-Expression $domain $locals }
        })
    } else { $nodes = @(Read-Binders $kind $binders $locals) }
    New-Abstraction ($kind -eq 'Lam' ? 'Lam' : 'Pi') $nodes (Read-Expression $body $locals)
}

function Read-Proof($block, $names) {
    $steps = @(Read-Steps $block)
    if (!$steps.Length) { throw 'Empty proof' }
    New-Node Proof @{ Steps = $steps; Names = $names.Clone() }
}

function Read-Case($words, $names) {
    $columns = if ($words[1] -is [ArrayLiteralAst]) { $words[1].Elements } else { ,@($words[1]) }
    $values = @(foreach ($column in $columns) { Read-Expression $column $names })
    # Name computed columns once. Distinct slots also allow matching x,x.
    $bindings = @()
    for ($i = 1; $i -lt $values.Length; $i++) {
        if ($values[$i].Kind -eq 'Var' -and [array]::IndexOf($values, $values[$i]) -eq $i) { continue }
        $var = New-Node Var column
        $bindings += @{ Variable = $var; Domain = $values[$i] }
        $values[$i] = $var
    }
    $motive = New-Node Hole $null
    $info = @{
        Constant = $true
        Induct = $words[0].Extent.Text -cin 'fold','induction'
        Refine = $words[0].Extent.Text -cin 'cases','induction'
        Open = $words.Count -eq 2 -and $words[0].Extent.Text -cin 'cases','induction'
        Motives = $null
        Rows = $null
        Rec = $null
        Root = $true
        Arms = [hashtable]::new([StringComparer]::Ordinal)
    }
    if ($info.Open) { return New-Node Case $info @($values[0], $motive) }
    if ($words.Count -eq 4) {
        $result = $words[2]
        if ($result -is [ParenExpressionAst] -and $result.Pipeline.PipelineElements[0] -is [CommandAst] -and
            $result.Pipeline.PipelineElements[0].GetCommandName() -cin 'returns','motives') {
            $info.Constant = $false
            $clause = Read-Words $result.Pipeline
            if ($clause[0].Extent.Text -ceq 'returns') { $motive = Read-Clause Lam $clause $names -Minimum 1 }
            else {
                $info.Motives = [hashtable]::new([StringComparer]::Ordinal)
                foreach ($arm in @(Read-Commands $clause[1].ScriptBlock)) {
                    $info.Motives.Add($arm[0].Extent.Text, (Read-Clause Lam $arm $names -Minimum 1))
                }
            }
        } else { $motive = Read-Expression $result $names }
    } elseif ($words.Count -ne 3) { throw 'Expected a value, optional result type and branches' }
    $arms = @(Read-Commands $words[-1].ScriptBlock)
    if (!$info.Induct) { $info.Rows = @(Read-Rows $arms $values $names) }
    elseif ($values.Length -gt 1) { throw 'A fold takes one value' }
    else {
        foreach ($arm in $arms) {
            $name = $arm[0].Extent.Text
            if ($info.Arms.ContainsKey($name)) { throw "Expected branch $name only once" }
            $info.Arms.Add($name, (Read-Clause Lam $arm $names))
        }
    }
    New-Abstraction Let $bindings (New-Node Case $info @($values[0], $motive))
}

# Constructors, branches and lambdas share a name, binders and a final expression.
function Read-Clause($kind, $words, $names, [int] $Minimum = 0) {
    $separator = $kind -eq 'Pi' ? ':' : '=>'
    $count = $words.Count - 3
    if ($count -lt $Minimum -or $words[-2].Extent.Text -cne $separator) {
        throw "Expected binders $separator body"
    }
    $binders = @($words | Select-Object -Skip 1 -First $count)
    Read-Abstraction $kind $binders $words[-1] $names
}

function Read-Name($name, $names, $explicit = $false) {
    switch -CaseSensitive ($name) {
        Prop { return New-Node Sort 0L }
        Type { return New-Node Sort 1L }
        _ {
            if ($refining) { return New-Node Goal $names.Clone() }
            return New-Node Hole $null
        }
    }
    if ($readingPattern -and $name -cmatch '^\?[a-zA-Z][a-zA-Z0-9_]*$') { return New-Node Capture $name }
    $capture = $captures[$name]
    if ($capture -and $capture.Outer -eq $names[$name]) { return $capture.Term }
    $symbol = $names[$name]
    if (!$symbol) { throw "Unknown name $name" }
    if ($explicit -or $symbol.Kind -ne 'Const') { return $symbol }
    if ($symbol.Data.Implicit) { $symbol = New-Node Auto $symbol.Data }
    elseif ($symbol.Data.Levels.Length) { $symbol = New-Node Poly $symbol.Data }
    for ($i = 0; $i -lt $names[$name].Data.Omitted; $i++) {
        $symbol = New-Application $symbol (New-Node Hole implicit)
    }
    $symbol
}

function Read-Call($command, $names) {
    if ($command.Redirections.Count) { throw 'Redirection is not supported' }
    if ($command -is [CommandExpressionAst]) { return Read-Expression $command.Expression $names }
    if ($command -isnot [CommandAst] -or $command.InvocationOperator -eq 'Dot') {
        throw "Unsupported command $command"
    }
    $words = $command.CommandElements
    if ($words.Count -eq 1) { return Read-Expression $words[0] $names }
    switch -CaseSensitive ($command.GetCommandName()) {
        { $_ -cin 'Sort','Type' } {
            if ($words.Count -ne 2) { throw 'Expected one universe level' }
            $level = Read-Level $words[1]
            if ($_ -ceq 'Type') { $level = New-Level succ $level }
            return New-Node Sort $level
        }
        explicit {
            if ($words.Count -ne 2) { throw 'Expected explicit name' }
            return Read-Name $words[1].Extent.Text $names $true
        }
        at {
            $ref = Read-Name $words[1].Extent.Text $names $true
            if ($ref.Kind -ne 'Const') { throw 'Expected a universe-polymorphic constant' }
            $levels = @(foreach ($node in ($words | Select-Object -Skip 2)) { Read-Level $node })
            return Get-Instance $ref.Data $levels
        }
        { $_ -cin 'arr','pi' } {
            if ($words.Count -lt 3) { throw "Expected $_ domain range" }
            return Read-Abstraction $_ $words[1..($words.Count - 2)] $words[-1] $names
        }
        fn { return Read-Clause Lam $words $names -Minimum 1 }
        let {
            $rec = $words[1].Extent.Text -ceq 'rec'
            $start = 1 + [int]$rec
            if ($words.Count -lt $start + 5 -or $words[-4].Extent.Text -cne '=' -or $words[-2].Extent.Text -cne 'in') {
                throw 'Expected let name args = value in body'
            }
            $name = $words[$start].Extent.Text
            Assert-Name $name
            $locals = $names.Clone()
            $argsAt = @($words | Select-Object -Skip ($start + 1) -SkipLast 4)
            $params = @(Read-Binders Lam $argsAt $locals)
            $rhs = Read-Expression $words[-3] $locals
            if ($rec) { Set-Recursion $rhs $name $params 0 }
            $value = New-Abstraction Lam $params $rhs
            $locals = $names.Clone()
            $var = $locals[$name] = New-Node Var $name
            $body = Read-Expression $words[-1] $locals
            return New-Node Let $var @($value, $body)
        }
        { $_ -cin 'fold','match' } { return Read-Case $words $names }
    }
    # The call operator allows an expression, including a lambda, in function position.
    $head = Read-Expression $words[0] $names
    $arguments = foreach ($word in $words[1..($words.Count - 1)]) { Read-Expression $word $names }
    New-Application $head $arguments
}

function Read-Pipeline($pipeline, $names) {
    if ($pipeline -isnot [PipelineAst] -or $pipeline.Background) { throw "Unsupported pipeline $pipeline" }
    $value = $null
    foreach ($stage in $pipeline.PipelineElements) {
        $fn = Read-Call $stage $names
        $value = if ($value) { New-Application $fn $value } else { $fn }
    }
    $value
}

# Commas form right-associated pairs. Inside @() they separate list elements.
# Constructor parameters are inferred from the fields and the expected type.
function New-Literal($name, $fields, $names) {
    if ($fields.Length -eq 1) { return $fields[0] }
    $ctor = Read-Name $name $names $true
    if ($ctor.Data.Levels.Length) { $ctor = New-Node Poly $ctor.Data }
    if ($ctor.Kind -notin 'Const','Poly' -or $world[$ctor.Data].Kind -ne 'Ctor') { throw "Expected constructor $name" }
    $params = @(for ($i = 0; $i -lt $world[$ctor.Data].Offset; $i++) { New-Node Hole implicit })
    if (!$fields.Length) { return New-Application $ctor $params }
    $tail = $fields[-1]
    for ($i = $fields.Length - 2; $i -ge 0; $i--) {
        $tail = New-Application $ctor ($params + @($fields[$i], $tail))
    }
    $tail
}

function Read-Expression($node, $names, [switch] $Explicit) {
    if ($node -is [Term]) { return $node }
    $site.Current = $node.Extent
    $result = switch ($node) {
        { $_ -is [StringConstantExpressionAst] } { Read-Name $node.Value $names $Explicit }
        { $_ -is [VariableExpressionAst] } { Read-Name $node.VariablePath.UserPath $names $Explicit }
        { $_ -is [ParenExpressionAst] } { Read-Pipeline $node.Pipeline $names }
        { $_ -is [ScriptBlockExpressionAst] } { Read-Proof $node.ScriptBlock $names }
        { $_ -is [BinaryExpressionAst] } {
            $ops = @{ Plus = 'add'; Minus = 'sub'; Multiply = 'mul'; Divide = 'div'; Rem = 'rem'
                      Ieq = 'eq'; Ilt = 'lt'; Igt = 'gt'; And = 'and'; Or = 'or' }
            $name = $ops[$node.Operator.ToString()]
            if (!$name) { throw "Unsupported operator $($node.Operator)" }
            $left = Read-Expression $node.Left $names
            $right = Read-Expression $node.Right $names
            New-Application (Read-Name $name $names) @($left, $right)
        }
        { $_ -is [UnaryExpressionAst] } {
            $name = @{ Minus = 'neg'; Not = 'not'; Exclaim = 'not' }[$node.TokenKind.ToString()]
            if (!$name) { throw "Unsupported operator $($node.TokenKind)" }
            New-Application (Read-Name $name $names) (Read-Expression $node.Child $names)
        }
        { $_ -is [ArrayLiteralAst] } {
            $items = foreach ($item in $node.Elements) { Read-Expression $item $names }
            New-Literal Pair $items $names
        }
        { $_ -is [ArrayExpressionAst] } {
            $items = @(foreach ($line in $node.SubExpression.Statements) {
                if ($line -is [PipelineAst] -and $line.GetPureExpression() -is [ArrayLiteralAst]) {
                    foreach ($item in $line.GetPureExpression().Elements) { Read-Expression $item $names }
                } else { Read-Pipeline $line $names }
            })
            New-Literal Cons ($items + (New-Literal Nil @() $names)) $names
        }
        { $_ -is [ConstantExpressionAst] -and $_.Value -is [int] -and $_.Value -ge 0 } {
            $nat = Read-Name Z $names
            for ($i = 0; $i -lt $node.Value; $i++) { $nat = New-Application (Read-Name S $names) $nat }
            $nat
        }
        default { throw "Unsupported syntax $node" }
    }
    $sites[$result] = $node.Extent
    $result
}

function Add-Families($names, $lines) {
    $headers = $names.Clone()
    $block = @(foreach ($line in $lines) {
        if ($line[0].Extent.Text -cne 'type' -or $line.Count -lt 6 -or
            $line[-4].Extent.Text -cne ':' -or $line[-2].Extent.Text -cne '=') {
            throw 'Expected an inductive family signature'
        }
        $name = $line[1].Extent.Text
        Assert-Name $name
        $binders = @($line | Select-Object -Skip 2 -First ($line.Count - 6))
        $locals = $headers.Clone()
        $header = @{ Omitted = 0 }
        $params = @(Read-Binders Pi $binders $locals $header)
        $signature = New-Abstraction Pi $params (Read-Expression $line[-3] $locals)
        $family = New-Family $name (Expand-Core $signature).Term $binders.Length
        $names.Add($name, $family)
        @{ Family = $family; Body = $line[-1].ScriptBlock; Omitted = $header.Omitted }
    })
    foreach ($item in $block) {
        $locals = $names.Clone()
        $info = $world[$item.Family.Data]
        foreach ($param in $info.Parameters) { $locals[$param.Variable.Data] = $param.Variable }
        $item.Constructors = @(foreach ($line in @(Read-Commands $item.Body)) {
            Assert-Name $line[0].Extent.Text
            $type = Read-Clause Pi $line $locals
            @{ Name = $line[0].Extent.Text; Type = (Expand-Core $type -scope $info.Scope).Term }
        })
    }
    $types = foreach ($item in $block) {
        $world[$item.Family.Data].Type
        $item.Constructors.ForEach('Type')
    }
    $levels = @(Get-DeclaredLevels $types)
    foreach ($item in $block) { $item.Family.Data.Levels = $levels }
    Publish-Block $block $names
}

function Publish-Block($block, $names) {
    Complete-Block $block
    foreach ($item in $block) {
        foreach ($ctor in $world[$item.Family.Data].Constructors) {
            $ctor.Ref.Data.Omitted = $item.Omitted
            $names.Add($ctor.Ref.Data.Name, $ctor.Ref)
        }
    }
}

function New-RuntimeEntry($term) {
    $erase = @{}
    $null = Get-TermType $term @{} $erase
    if ($erase[$term] -is [bool]) { throw 'Use check for a type or proof' }
    Assert-Computable $term $erase
    @{ Term = $term; Erase = $erase }
}

function Read-Program([scriptblock] $Program, $world, $names = $null, $mode = 'Program', $targets = $null) {
    # Private to this invocation. Local let values shadow this empty environment.
    $site = @{ Current = $Program.Ast.Extent }
    $sites = @{}
    $readingPattern = $false
    $captures = [hashtable]::new([StringComparer]::Ordinal)
    if ($mode -notin 'Program','Module') { $tactics = New-Registry }
    $refining = $false
    $scripts = $null
    $entries = [Collections.Generic.List[object]]::new()
    trap {
        $where = $site.Current
        $file = $where.File ?? '<script>'
        $errorInfo = $_.Exception
        if ($errorInfo -is [ProofFailure] -or ($errorInfo -is [Management.Automation.RuntimeException] -and $errorInfo.WasThrownFromThrowStatement)) {
            throw [IO.InvalidDataException]::new("${file}:$($where.StartLineNumber):$($where.StartColumnNumber)  $($errorInfo.Message)")
        }
        throw $_
    }
    $scope = @{}
    $definitions = @{}
    $universes = [ordered]@{}
    $names ??= [hashtable]::new([StringComparer]::Ordinal)
    foreach ($line in @(Read-Source $Program.Ast)) {
        $site.Current = $line[0].Extent
        if ($line.Count -lt 2) { throw "Missing argument to $($line[0].Extent.Text)" }
        $command, $name = $line[0].Extent.Text, $line[1]
        if ($command -ceq 'use' -and $name.Extent.Text -ceq 'Prelude' -and $line.Count -eq 2) {
            $null = Read-Program $prelude $world $names Prelude
            continue
        }
        if ($command -ceq 'use' -and $name.Extent.Text -ceq 'Logic' -and $line.Count -eq 2) {
            # Check the fixed signatures in isolation. User names cannot redirect a primitive.
            $imports = [hashtable]::new([StringComparer]::Ordinal)
            $null = Read-Program $logic $world $imports Library
            foreach ($key in $imports.Keys) {
                if ($key -cin $logicExports) { $names.Add($key, $imports[$key]) }
                else { $world[$imports[$key].Data].Private = $true }
            }
            continue
        }
        if ($command -ceq 'tactic') {
            if ($line.Count -ne 3 -or $line[2] -isnot [ScriptBlockExpressionAst]) { throw 'Expected tactic name { steps }' }
            Add-Tactic $name.Extent.Text (Read-Quotation $line[2].ScriptBlock)
            continue
        }
        if ($command -ceq 'universe') {
            foreach ($word in ($line | Select-Object -Skip 1)) {
                Assert-Name $word.Extent.Text
                $universes.Add($word.Extent.Text, (New-Level param $word.Extent.Text))
            }
            continue
        }
        if ($mode -eq 'Program' -and $command -cin 'check','run' -and $line.Count -eq 2) {
            $term = (Expand-Core (Read-Expression $name $names -Explicit)).Term
            if ($command -ceq 'run') { $entries.Add((New-RuntimeEntry $term)) }
            else { $entries.Add((Get-Head (Get-TermType $term @{})).ToString()) }
            continue
        }
        if ($command -ceq 'mutual') {
            Add-Families $names @(Read-Commands $name.ScriptBlock)
            continue
        }
        if ($command -ceq 'type') {
            Add-Families $names (,$line)
            continue
        }
        $marked = $command -ceq 'noncomputable'
        if ($marked) {
            $line = $line[1..($line.Count - 1)]
            $command = $line[0].Extent.Text
        }
        $recursive = $command -ceq 'let' -and $line[1].Extent.Text -ceq 'rec'
        if ($recursive) { $line = $line[1..($line.Count - 1)] }
        $name = $line[1].Extent.Text
        Assert-Name $name
        $primitive = $mode -eq 'Library' -and $command -ceq 'primitive'
        $target = $mode -eq 'Spec' -and $command -ceq 'theorem'
        if (!$marked -and ($command -ceq 'axiom' -or $primitive -or $target)) {
            $signature = (Expand-Core (Read-Clause Pi $line[1..($line.Count - 1)] $names) -AsType).Term
            $symbol = [Symbol]::new($name, @(Get-DeclaredLevels $signature))
            if ($target) {
                # A challenge is a closed proposition. Never bind it as a premise.
                if ((Get-Sort $signature @{}) -ne 0) { throw "Expected a proposition for $name" }
                $targets.Add($name, @{ Type = $signature; Levels = $symbol.Levels })
                continue
            }
            $kind = $primitive ? $name : 'Axiom'
            $names.Add($name, (Add-Postulate $symbol $signature $kind ($mode -eq 'Library')))
            continue
        }
        if ($command -cnotin 'let','opaque' -or $line.Count -lt 4 -or $line[-2].Extent.Text -cne '=') {
            throw 'Expected a declaration, check or run'
        }
        $annotated = $line.Count -ge 6 -and $line[-4].Extent.Text -ceq ':'
        $count = $line.Count - 4 - 2 * [int]$annotated
        $binders = @($line | Select-Object -Skip 2 -First $count)
        # Read the telescope once. For an annotated lambda the Pi type
        # supplies every domain during bidirectional checking.
        $locals = $names.Clone()
        $header = @{ Omitted = 0 }
        $params = @(Read-Binders ($annotated ? 'Pi' : 'Lam') $binders $locals $header)
        $rhs = Read-Expression $line[-1] $locals
        if ($recursive) { Set-Recursion $rhs $name $params $header.Omitted }
        $goal = if ($annotated) {
            $signature = New-Abstraction Pi $params (Read-Expression $line[-3] $locals)
            foreach ($param in $params) { $param.Domain = New-Node Hole $null }
            (Expand-Core $signature -AsType).Term
        }
        $body = New-Abstraction Lam $params $rhs
        $candidate = Expand-Core $body $goal -Generalize
        $levels = @(Get-DeclaredLevels @($candidate.Term, $goal)) + @($candidate.Levels -ne 1)
        $symbol = [Symbol]::new($name, $levels)
        $symbol.Implicit = $candidate.Levels.Length
        $symbol.Omitted = $header.Omitted
        $kind = $command -ceq 'opaque' ? 'Opaque' : 'Def'
        $names.Add($name, (Add-Definition $symbol $candidate.Term $goal $kind $marked))
    }
    return ,$entries
}

function Invoke-DT([scriptblock] $Program, [Alias("Tactics")] [hashtable[]] $Libraries = @()) {
    $tactics = New-Registry $Libraries
    $world = @{}
    $computed = @{}
    $entries = Read-Program $Program $world
    if ($entries.Count) { Invoke-Core $entries $world }
}

Export-ModuleMember -Function Invoke-DT, Get-DTVerdict, New-DTTactic
