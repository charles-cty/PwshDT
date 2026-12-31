#requires -Version 7.5
using namespace System.Management.Automation.Language
using module ./Core.psm1
using module ./Emit.psm1
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

. "$PSScriptRoot/Evaluation.ps1"
. "$PSScriptRoot/Kernel.ps1"
. "$PSScriptRoot/Elaboration.ps1"
. "$PSScriptRoot/Runtime.ps1"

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
    if ($name -cnotmatch '\A[A-Za-z][A-Za-z0-9_]*\z' -or
        $name -cin 'Prop','Type','fn','pi','arr','let','match','fold','returns') {
        throw "Invalid name $name"
    }
}

function Read-Binders($kind, $binders, $locals) {
    foreach ($binder in $binders) {
        if ($binder -is [ParenExpressionAst]) {
            $pair = Read-Words $binder.Pipeline
            if ($pair.Count -ne 2) { throw 'Expected (name type)' }
            $name = $pair[0].Extent.Text
            $type = Read-Expression $pair[1] $locals
        } elseif ($kind -eq 'Lam') {
            $name = $binder.Extent.Text
            $type = New-Node Hole $null
        } else { throw 'Expected a typed binder (name type)' }
        Assert-Name $name
        $locals[$name] = New-Node Var $name
        @{ Variable = $locals[$name]; Domain = $type }
    }
}

function Read-Abstraction($kind, $binders, $body, $names) {
    $locals = $names.Clone()
    $nodes = @(Read-Binders $kind $binders $locals)
    New-Abstraction $kind $nodes (Read-Expression $body $locals)
}

function Read-Proof($block, $names) {
    $steps = @(Read-Commands $block)
    if (!$steps.Length) { throw 'Empty proof' }
    $binders = @()
    foreach ($step in $steps) {
        if ($step[0].Extent.Text -cne 'intro') { break }
        if ($step.Count -ne 2) { throw 'Expected intro name' }
        $binders += $step[1]
    }
    if ($binders.Length -ne $steps.Length - 1) { throw 'Expected a final tactic' }
    $last = $steps[-1]
    if ($last[0].Extent.Text -ceq 'exact' -and $last.Count -eq 2) { $body = $last[1] }
    elseif ($last[0].Extent.Text -ceq 'rfl' -and $last.Count -eq 1) { $body = New-Node Rfl $null }
    else { throw 'Expected exact or rfl' }
    Read-Abstraction Lam $binders $body $names
}

function Read-Case($words, $names) {
    $major = Read-Expression $words[1] $names
    $motive = New-Node Hole $null
    $info = @{ Constant = $true; Names = @(); Induct = $words[0].Extent.Text -ceq 'fold' }
    if ($words.Count -eq 4) {
        $result = $words[2]
        if ($result -is [ParenExpressionAst] -and $result.Pipeline.PipelineElements[0] -is [CommandAst] -and
            $result.Pipeline.PipelineElements[0].GetCommandName() -ceq 'returns') {
            $argsList = Read-Words $result.Pipeline
            $info.Constant = $false
            $motive = Read-Lambda $argsList $names
        } else { $motive = Read-Expression $result $names }
    } elseif ($words.Count -ne 3) { throw 'Expected a value, optional result type and branches' }
    $branches = @(foreach ($arm in @(Read-Commands $words[-1].ScriptBlock)) {
        if ($arm.Count -lt 3 -or $arm[-2].Extent.Text -cne '=>') { throw 'Expected Constructor args => result' }
        $info.Names += $arm[0].Extent.Text
        $binders = @($arm | Select-Object -Skip 1 -First ($arm.Count - 3))
        Read-Abstraction Lam $binders $arm[-1] $names
    })
    New-Node Case $info (@($major, $motive) + $branches)
}

function Read-Lambda($words, $names) {
    if ($words.Count -lt 4 -or $words[-2].Extent.Text -cne '=>') { throw 'Expected args => body' }
    Read-Abstraction Lam $words[1..($words.Count - 3)] $words[-1] $names
}

function Read-Name($name, $names, $explicit = $false) {
    switch -CaseSensitive ($name) {
        Prop { return New-Node Sort 0L }
        Type { return New-Node Sort 1L }
        _ { return New-Node Hole $null }
    }
    $symbol = $names[$name]
    if (!$symbol) { throw "Unknown name $name" }
    if (!$explicit -and $templates[$symbol.Data]) { return New-Node Auto $symbol.Data }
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
        Type {
            if ($words.Count -ne 2 -or $words[1] -isnot [ConstantExpressionAst] -or
                $words[1].Value -isnot [int] -or $words[1].Value -lt 0) {
                throw 'Expected a nonnegative universe level'
            }
            return New-Node Sort (1L + $words[1].Value)
        }
        arr {
            if ($words.Count -lt 3) { throw 'Expected arr domain range' }
            $term = Read-Expression $words[-1] $names
            for ($i = $words.Count - 2; $i -gt 0; $i--) {
                $domain = Read-Expression $words[$i] $names
                $term = New-Node Pi (New-Node Var _) @($domain, $term)
            }
            return $term
        }
        pi {
            if ($words.Count -lt 3) { throw 'Expected pi (name type) body' }
            return Read-Abstraction Pi $words[1..($words.Count - 2)] $words[-1] $names
        }
        fn { return Read-Lambda $words $names }
        let {
            if ($words.Count -ne 6 -or $words[2].Extent.Text -cne '=' -or $words[4].Extent.Text -cne 'in') {
                throw 'Expected let name = value in body'
            }
            $name = $words[1].Extent.Text
            Assert-Name $name
            $value = Read-Expression $words[3] $names
            $locals = $names.Clone()
            $var = $locals[$name] = New-Node Var $name
            $body = Read-Expression $words[5] $locals
            return New-Node Let $var @($value, $body)
        }
        { $_ -cin 'fold', 'match' } { return Read-Case $words $names }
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
    $ctor = Read-Name $name $names
    if ($ctor.Kind -ne 'Const' -or $world[$ctor.Data].Kind -ne 'Ctor') { throw "Expected constructor $name" }
    $params = @(for ($i = 0; $i -lt $world[$ctor.Data].Offset; $i++) { New-Node Hole $null })
    New-Application $ctor ($params + $fields)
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
            $items = $node.Elements
            $pair = Read-Expression $items[-1] $names
            for ($i = $items.Count - 2; $i -ge 0; $i--) {
                $pair = New-Literal Pair @((Read-Expression $items[$i] $names), $pair) $names
            }
            $pair
        }
        { $_ -is [ArrayExpressionAst] } {
            $items = @(foreach ($line in $node.SubExpression.Statements) {
                if ($line -is [PipelineAst] -and $line.PipelineElements.Count -eq 1 -and
                    $line.PipelineElements[0] -is [CommandExpressionAst] -and
                    $line.PipelineElements[0].Expression -is [ArrayLiteralAst]) {
                    foreach ($item in $line.PipelineElements[0].Expression.Elements) { Read-Expression $item $names }
                } else { Read-Pipeline $line $names }
            })
            $list = New-Literal Nil @() $names
            for ($i = $items.Length - 1; $i -ge 0; $i--) {
                $list = New-Literal Cons @($items[$i], $list) $names
            }
            $list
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

function Add-Family($names, $name, $binders, $annotation, $block) {
    $signature = Read-Abstraction Pi $binders $annotation $names
    $family = New-Family $name (Expand-Core $signature).Term $binders.Length
    $names.Add($name, $family)
    $locals = $names.Clone()
    $info = $world[$family.Data]
    foreach ($param in $info.Parameters) { $locals[$param.Variable.Data] = $param.Variable }
    $constructors = @(foreach ($line in @(Read-Commands $block)) {
        Assert-Name $line[0].Extent.Text
        if ($line.Count -lt 3 -or $line[-2].Extent.Text -cne ':') { throw 'Expected constructor result type' }
        $fields = @($line | Select-Object -Skip 1 -First ($line.Count - 3))
        $type = Read-Abstraction Pi $fields $line[-1] $locals
        @{ Name = $line[0].Extent.Text; Type = (Expand-Core $type -scope $info.Scope).Term }
    })
    Complete-Family $family $constructors
    foreach ($ctor in $info.Constructors) { $names.Add($ctor.Ref.Data.Name, $ctor.Ref) }
}

function Invoke-DT([scriptblock] $Program) {
    # Private to this invocation. Local let values shadow this empty environment.
    $site = @{ Current = $Program.Ast.Extent }
    $sites = @{}
    $code = @{}
    $entries = [Collections.Generic.List[object]]::new()
    $erased = New-Node Erased $null
    trap {
        $where = $site.Current
        $file = $where.File ?? '<script>'
        throw "${file}:$($where.StartLineNumber):$($where.StartColumnNumber)  $($_.Exception.Message)"
    }
    $definitions = @{}
    $world = @{}
    $templates = @{}
    $names = [hashtable]::new([StringComparer]::Ordinal)
    foreach ($line in @(Read-Commands $Program.Ast)) {
        $site.Current = $line[0].Extent
        if ($line.Count -lt 2) { throw "Missing argument to $($line[0].Extent.Text)" }
        $command, $name = $line[0].Extent.Text, $line[1]
        if ($command -cin 'check','run' -and $line.Count -eq 2) {
            $term = (Expand-Core (Read-Expression $name $names -Explicit)).Term
            $erase = if ($command -ceq 'run') { @{} }
            $type = Get-TermType $term @{} $erase
            if ($command -ceq 'check') { $entries.Add((Get-Head $type).ToString()) }
            else {
                $runtime = ConvertTo-Runtime $term $erase
                if ($runtime -eq $erased) { throw 'Use check for a type or proof' }
                $entries.Add($runtime)
            }
            continue
        }
        if ($command -cnotin 'type','let' -or $line.Count -lt 4 -or $line[-2].Extent.Text -cne '=') {
            throw 'Expected type, let, check or run'
        }
        $name = $name.Extent.Text
        Assert-Name $name
        $annotated = $line.Count -ge 6 -and $line[-4].Extent.Text -ceq ':'
        $count = $line.Count - 4 - 2 * [int]$annotated
        $binders = @($line | Select-Object -Skip 2 -First $count)
        if ($command -ceq 'type') {
            if (!$annotated) { throw 'Expected an inductive family signature' }
            Add-Family $names $name $binders $line[-3] $line[-1].ScriptBlock
            continue
        }
        # Read the telescope once. For an annotated lambda the Pi type
        # supplies every domain during bidirectional checking.
        $locals = $names.Clone()
        $params = @(Read-Binders ($annotated ? 'Pi' : 'Lam') $binders $locals)
        $goal = if ($annotated) {
            $signature = New-Abstraction Pi $params (Read-Expression $line[-3] $locals)
            foreach ($param in $params) { $param.Domain = New-Node Hole $null }
            (Expand-Core $signature -AsType).Term
        }
        $body = New-Abstraction Lam $params (Read-Expression $line[-1] $locals)
        $candidate = Expand-Core $body $goal -Generalize
        $symbol = [Symbol]::new($name, @())
        $ref = Add-Definition $symbol $candidate.Term $goal
        if ($candidate.Implicit) {
            $templates[$symbol] = @{ Body = $body; Implicit = $candidate.Implicit }
        }
        $names.Add($name, $ref)
    }
    if ($entries.Count) { Invoke-Core $entries $world $code }
}

Export-ModuleMember -Function Invoke-DT
