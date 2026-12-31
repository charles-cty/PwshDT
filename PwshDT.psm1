#requires -Version 7.5
using namespace System.Management.Automation.Language
using namespace System.Reflection.Metadata
using namespace System.Reflection.PortableExecutable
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
. "$PSScriptRoot/Modules.ps1"
. "$PSScriptRoot/Prelude.ps1"
. "$PSScriptRoot/Logic.ps1"
. "$PSScriptRoot/Verdict.ps1"

# This optional library uses the same elaborator and kernel as the program.
# The two levels of wfFix describe the input and result sorts, respectively.
$wellFounded = {
    universe wfA wfB
    type Acc (arg $A : Sort wfA) (arg $r : arr $A $A Prop) : (arr $A Prop) = {
        AccIntro (arg $x : $A) (arg $step : pi (arg $y : $A) (arr (& $r $y $x) (Acc $A $r $y))) : (Acc $A $r $x)
    }
    let WellFounded (arg $A : Sort wfA) (arg $r : arr $A $A Prop) = pi (arg $x : $A) (Acc $A $r $x)
    let wfStep (arg $A : Sort wfA) (arg $r : arr $A $A Prop) (arg $B : arr $A (Sort wfB)) = (
        pi (arg $x : $A) (arr (pi (arg $y : $A) (arr (& $r $y $x) (& $B $y))) (& $B $x))
    )
    let wfFix (arg $A : Sort wfA) (arg $r : arr $A $A Prop) (arg $wf : WellFounded $A $r) = (
        fn (arg $B : arr $A (Sort wfB)) (arg $f : wfStep $A $r $B) (arg $x : $A) => fold (& $wf $x) (returns $z $p => $B $z) {
            AccIntro $n $step $ih => $f $n $ih
        }
    )
}

# Keep the native AST and extents up to elaboration. Never invoke a user block.
function Read-Commands([ScriptBlockAst] $block, [switch] $Branches) {
    if ($block.ParamBlock -or $block.BeginBlock -or $block.ProcessBlock -or
        $block.CleanBlock -or $block.DynamicParamBlock -or $block.UsingStatements.Count -or
        !$block.EndBlock.Unnamed -or $block.EndBlock.Traps) { throw 'Expected a command block' }
    foreach ($statement in $block.EndBlock.Statements) { Read-Words $statement -Branches:$Branches }
}

function Read-Words($pipeline, [switch] $Branches) {
    if ($pipeline -isnot [PipelineAst] -or $pipeline.Background -or
        (!$Branches -and $pipeline.PipelineElements.Count -ne 1)) { throw "Expected one command at $pipeline" }
    foreach ($command in $pipeline.PipelineElements) {
        if ($command -isnot [CommandAst] -or $command.Redirections.Count -or
            $command.InvocationOperator -ne 'Unknown') { throw "Unsupported command $command" }
        ,$command.CommandElements
    }
}

function Assert-Name($name) {
    if ($name -cnotmatch '\A[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*\z' -or
        $name -cin 'Prop','Type','Sort','at','fn','pi','arr','let','match','fold','returns') {
        throw "Invalid name $name"
    }
}

function Assert-Local($name) {
    if ($name -cnotmatch '\A\$[A-Za-z][A-Za-z0-9_]*\z') { throw "Expected a local variable, got $name" }
}

# Only inspect this level. Parenthesized forms and blocks each occupy one word.
function Find-Separator($words, $token, $minimum) {
    $i = [array]::IndexOf($words.ForEach('Extent').ForEach('Text'), $token)
    if ($i -lt $minimum -or $i -eq $words.Count - 1) {
        $site.Current = $words[0].Extent
        throw "Expected $token followed by a term"
    }
    $i
}

function Read-Binders($kind, $binders, $locals, $header = $null) {
    $position = 0
    foreach ($binder in $binders) {
        $site.Current = $binder.Extent
        if ($binder -is [ParenExpressionAst]) {
            $pair = Read-Words $binder.Pipeline
            $colon = Find-Separator $pair ':' 2
            $items = $pair[1..($colon - 1)]
            if ($pair[0].Extent.Text -ceq 'implicit') {
                if (!$header -or $position -ne $header.Omitted) { throw 'Expected leading implicit parameters' }
                $header.Omitted += $items.Count
            } elseif ($pair[0].Extent.Text -cne 'arg') { throw 'Expected (arg $name : type)' }
            $type = Read-Form $pair[($colon + 1)..($pair.Count - 1)] $locals
        } elseif ($kind -eq 'Lam') {
            $items = @($binder)
            $type = New-Node Hole $null
        } else { throw 'Expected (arg $name : type)' }
        foreach ($item in $items) {
            $position++
            $site.Current = $item.Extent
            $name = $item.Extent.Text
            $var = New-Node Var $name
            if ($name -ne '_' -or $kind -ne 'Lam') {
                Assert-Local $name
                $locals[$name] = $var
            }
            @{ Variable = $var; Domain = $type }
        }
    }
}

function Read-Abstraction($kind, $binders, $body, $names) {
    $locals = $names.Clone()
    if ($kind -eq 'arr') {
        $nodes = @(foreach ($domain in $binders) {
            @{ Variable = New-Node Var _; Domain = Read-Expression $domain $locals }
        })
    } else { $nodes = @(Read-Binders $kind $binders $locals) }
    New-Abstraction ($kind -eq 'Lam' ? 'Lam' : 'Pi') $nodes (Read-Form $body $locals)
}

function Read-Proof($block, $names) {
    $steps = @(Read-Steps $block)
    if (!$steps.Length) { throw 'Empty proof' }
    New-Node Proof @{ Steps = $steps; Names = $names.Clone() }
}

function Read-Case($words, $names) {
    $columns = if ($words[1] -is [ArrayLiteralAst]) { $words[1].Elements } else { ,@($words[1]) }
    $values = @(foreach ($column in $columns) { Read-Expression $column $names })
    # Name computed columns once. Distinct slots also allow matching $x,$x.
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
                foreach ($arm in @(Read-Commands $clause[1].ScriptBlock -Branches)) {
                    $info.Motives.Add($arm[0].Extent.Text, (Read-Clause Lam $arm $names -Minimum 1))
                }
            }
        } else { $motive = Read-Expression $result $names }
    } elseif ($words.Count -ne 3) { throw 'Expected a value, optional result type and branches' }
    if ($words[-1] -isnot [ScriptBlockExpressionAst]) { throw 'Expected a branch block' }
    $arms = @(Read-Commands $words[-1].ScriptBlock -Branches)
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
    $at = Find-Separator $words $separator ($Minimum + 1)
    $binders = @($words | Select-Object -Skip 1 -First ($at - 1))
    Read-Abstraction $kind $binders $words[($at + 1)..($words.Count - 1)] $names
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
    $symbol = $names[$name]
    $capture = $captures[$name]
    if ($capture -and $capture.Outer -eq $symbol) {
        if (!$capture.Global) { return $capture.Term }
        $symbol = $capture.Term
    }
    if (!$symbol) { throw "Unknown name $name" }
    if ($explicit -or $symbol.Kind -ne 'Const') { return $symbol }
    $omitted = $symbol.Data.Omitted
    if ($symbol.Data.Implicit) { $symbol = New-Node Auto $symbol.Data }
    elseif ($symbol.Data.Levels.Length) { $symbol = New-Node Poly $symbol.Data }
    for ($i = 0; $i -lt $omitted; $i++) {
        $symbol = New-Application $symbol (New-Node Hole implicit)
    }
    $symbol
}

function Read-Form($words, $names, [switch] $Explicit) {
    if ($words.Count -eq 1) { return Read-Expression $words[0] $names -Explicit:$Explicit }
    $site.Current = $words[0].Extent
    $term = switch -CaseSensitive ($words[0].Extent.Text) {
        { $_ -cin 'Sort','Type' } {
            if ($words.Count -ne 2) { throw 'Expected one universe level' }
            $level = Read-Level $words[1]
            if ($_ -ceq 'Type') { $level = New-Level succ $level }
            New-Node Sort $level
        }
        explicit {
            if ($words.Count -ne 2) { throw 'Expected explicit name' }
            $ref = Read-Name $words[1].Extent.Text $names $true
            if ($ref.Kind -eq 'Const' -and $ref.Data.Levels.Length) { New-Node Poly $ref.Data }
            else { $ref }
        }
        at {
            $ref = Read-Name $words[1].Extent.Text $names $true
            if ($ref.Kind -ne 'Const') { throw 'Expected a universe-polymorphic constant' }
            $levels = @(foreach ($node in ($words | Select-Object -Skip 2)) { Read-Level $node })
            Get-Instance $ref.Data $levels
        }
        { $_ -cin 'arr','pi' } {
            if ($words.Count -lt 3) { throw "Expected $_ domain range" }
            Read-Abstraction $_ $words[1..($words.Count - 2)] @($words[-1]) $names
        }
        fn { Read-Clause Lam $words $names -Minimum 1 }
        let {
            $rec = $words[1].Extent.Text -ceq 'rec'
            $start = 1 + [int]$rec
            $eq = Find-Separator $words '=' ($start + 1)
            $inAt = Find-Separator $words 'in' ($eq + 2)
            $name = $words[$start].Extent.Text
            Assert-Local $name
            $locals = $names.Clone()
            $argsAt = @($words | Select-Object -Skip ($start + 1) -First ($eq - $start - 1))
            $params = @(Read-Binders Lam $argsAt $locals)
            $rhs = Read-Form $words[($eq + 1)..($inAt - 1)] $locals
            if ($rec) { Set-Recursion $rhs $name $params 0 }
            $value = New-Abstraction Lam $params $rhs
            $locals = $names.Clone()
            $var = $locals[$name] = New-Node Var $name
            $body = Read-Form $words[($inAt + 1)..($words.Count - 1)] $locals
            New-Node Let $var @($value, $body)
        }
        { $_ -cin 'fold','match' } { Read-Case $words $names }
        default {
            $head = Read-Expression $words[0] $names -Head
            $arguments = foreach ($word in $words[1..($words.Count - 1)]) { Read-Expression $word $names }
            New-Application $head $arguments
        }
    }
    $sites[$term] = $words[0].Extent
    $term
}

function Read-Pipeline($pipeline, $names) {
    if ($pipeline -isnot [PipelineAst] -or $pipeline.Background) { throw "Unsupported pipeline $pipeline" }
    $value = $null
    foreach ($stage in $pipeline.PipelineElements) {
        if ($stage.Redirections.Count) { throw 'Redirection is not supported' }
        $fn = if ($stage -is [CommandExpressionAst]) { Read-Expression $stage.Expression $names }
        elseif ($stage -is [CommandAst] -and $stage.InvocationOperator -ne 'Dot') {
            Read-Form $stage.CommandElements $names
        } else { throw "Unsupported command $stage" }
        $value = if ($value) { New-Application $fn $value } else { $fn }
    }
    $value
}

# Commas form right-associated pairs. Inside @() they separate list elements.
# Constructor parameters are inferred from the fields and the expected type.
function New-Literal($name, $fields, $names) {
    if ($fields.Length -eq 1) { return $fields[0] }
    $ctor = Read-Name $name $names $true
    if ($ctor.Kind -ne 'Const' -or $world[$ctor.Data].Kind -ne 'Ctor') { throw "Expected constructor $name" }
    if ($ctor.Data.Levels.Length) { $ctor = New-Node Poly $ctor.Data }
    $params = @(for ($i = 0; $i -lt $world[$ctor.Data].Offset; $i++) { New-Node Hole implicit })
    if (!$fields.Length) { return New-Application $ctor $params }
    $tail = $fields[-1]
    for ($i = $fields.Length - 2; $i -ge 0; $i--) {
        $tail = New-Application $ctor ($params + @($fields[$i], $tail))
    }
    $tail
}

function Read-Expression($node, $names, [switch] $Explicit, [switch] $Head) {
    if ($node -is [Term]) { return $node }
    $site.Current = $node.Extent
    $result = switch ($node) {
        { $_ -is [StringConstantExpressionAst] -or $_ -is [VariableExpressionAst] } {
            $name = $node.Extent.Text
            # Only a call with arguments can use a bare local function name.
            if ($Head -and $node -is [StringConstantExpressionAst] -and
                ($names['$' + $name] -or $captures['$' + $name])) { $name = '$' + $name }
            Read-Name $name $names $Explicit
        }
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
            $items = @(foreach ($item in $node.Elements) { Read-Expression $item $names })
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
        if ($line[0].Extent.Text -cne 'type' -or $line[-1] -isnot [ScriptBlockExpressionAst] -or
            $line[-2].Extent.Text -cne '=') { throw 'Expected an inductive family signature' }
        $name = $line[1].Extent.Text
        Assert-Name $name
        $colon = Find-Separator $line ':' 2
        if ($colon -ge $line.Count - 3) { throw 'Expected a family type' }
        $locals = $headers.Clone()
        $header = @{ Omitted = 0 }
        $params = @(Read-Binders Pi @($line | Select-Object -Skip 2 -First ($colon - 2)) $locals $header)
        $signature = New-Abstraction Pi $params (Read-Form $line[($colon + 1)..($line.Count - 3)] $locals)
        $family = New-Family $name (Expand-Core $signature).Term $params.Length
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
    $universes = [Collections.Specialized.OrderedDictionary]::new([StringComparer]::Ordinal)
    $names ??= [hashtable]::new([StringComparer]::Ordinal)
    foreach ($line in @(Read-Commands $Program.Ast)) {
        $site.Current = $line[0].Extent
        if ($line.Count -lt 2) { throw "Missing argument to $($line[0].Extent.Text)" }
        $command, $name = $line[0].Extent.Text, $line[1]
        if ($command -ceq 'use' -and $line.Count -eq 2) {
            Import-Unit $name.Extent.Text $names
            continue
        }
        if ($command -ceq 'tactic') {
            if ($line.Count -ne 3 -or $line[2] -isnot [ScriptBlockExpressionAst]) { throw 'Expected tactic name { steps }' }
            $quote = Read-Quotation $line[2].ScriptBlock $names
            Add-Tactic $name.Extent.Text $quote
            if ($mode -eq 'Module') { $exports.Add($name.Extent.Text, $quote.Source) }
            continue
        }
        if ($command -ceq 'universe') {
            foreach ($word in ($line | Select-Object -Skip 1)) {
                Assert-Name $word.Extent.Text
                $universes.Add($word.Extent.Text, (New-Level param $word.Extent.Text))
            }
            continue
        }
        if ($mode -eq 'Program' -and $command -cin 'check','run') {
            $term = (Expand-Core (Read-Form $line[1..($line.Count - 1)] $names -Explicit)).Term
            if ($command -ceq 'run') { $entries.Add((New-RuntimeEntry $term)) }
            else { $entries.Add((Get-Head (Get-TermType $term @{})).ToString()) }
            continue
        }
        if ($command -ceq 'mutual' -and $line.Count -eq 2 -and $name -is [ScriptBlockExpressionAst]) {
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
        if ($command -cnotin 'let','opaque') { throw 'Expected a declaration, check or run' }
        $eq = Find-Separator $line '=' 2
        $colon = [array]::IndexOf($line.ForEach('Extent').ForEach('Text'), ':', 2, ($eq - 2))
        $annotated = $colon -ge 0
        if ($colon -eq $eq - 1) { throw 'Expected a result type' }
        $binders = @($line | Select-Object -Skip 2 -First (($annotated ? $colon : $eq) - 2))
        # Read the telescope once. For an annotated lambda the Pi type
        # supplies every domain during bidirectional checking.
        $locals = $names.Clone()
        $header = @{ Omitted = 0 }
        $params = @(Read-Binders ($annotated ? 'Pi' : 'Lam') $binders $locals $header)
        $rhs = Read-Form $line[($eq + 1)..($line.Count - 1)] $locals
        if ($recursive) { Set-Recursion $rhs $name $params $header.Omitted }
        $goal = if ($annotated) {
            $signature = New-Abstraction Pi $params (Read-Form $line[($colon + 1)..($eq - 1)] $locals)
            foreach ($param in $params) { $param.Domain = New-Node Hole $null }
            (Expand-Core $signature -AsType).Term
        }
        $body = New-Abstraction Lam $params $rhs
        $candidate = Expand-Core $body $goal -Generalize
        $levels = @(Get-DeclaredLevels @($candidate.Term, $goal) $candidate.Levels)
        $symbol = [Symbol]::new($name, $levels)
        $symbol.Implicit = $candidate.Levels.Length
        $symbol.Omitted = $header.Omitted
        $kind = $command -ceq 'opaque' ? 'Opaque' : 'Def'
        $names.Add($name, (Add-Definition $symbol $candidate.Term $goal $kind $marked))
    }
    return ,$entries
}

function Invoke-DT([scriptblock] $Program, [Alias('Tactics')] [hashtable[]] $Libraries = @(),
                   [string[]] $ModulePath = @()) {
    $units = New-Units $ModulePath $true $Libraries
    $tactics = New-Registry $Libraries
    $world = @{}
    $computed = @{}
    $entries = Read-Program $Program $world
    if ($entries.Count) { Invoke-Core $entries $world }
}

Export-ModuleMember -Function Invoke-DT, Get-DTVerdict, New-DTTactic, Export-DTModule
