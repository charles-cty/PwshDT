#requires -Version 7.5
using namespace System.Management.Automation.Language
using module ./Core.psm1
using module ./Emit.psm1
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

. "$PSScriptRoot/Evaluation.ps1"
. "$PSScriptRoot/Kernel.ps1"
. "$PSScriptRoot/Elaboration.ps1"

# Read only command syntax. Never invoke a user block, even for a literal.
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
    $words = foreach ($word in $command.CommandElements) {
        switch ($word) {
            { $_ -is [StringConstantExpressionAst] } { $word.Value }
            { $_ -is [ParenExpressionAst] } { Read-Words $word.Pipeline }
            { $_ -is [ScriptBlockExpressionAst] } { $word.ScriptBlock }
            { $_ -is [ConstantExpressionAst] -and $_.Value -is [int] } { $word.Value }
            default { throw "Unsupported syntax $word" }
        }
    }
    return ,@($words)
}

function Assert-Name($name) {
    if ($name -isnot [string] -or $name -cnotmatch '\A[A-Za-z][A-Za-z0-9_]*\z' -or
        $name -cin 'Prop','Type','fn','pi','arr','let','match','fold','returns') {
        throw "Invalid name $name"
    }
}

function Read-Abstraction($kind, $binders, $body, $names) {
    $locals = $names.Clone()
    $nodes = @(foreach ($binder in $binders) {
        if ($binder -is [array] -and $binder.Length -eq 2) {
            $name, $annotation = $binder
            $type = Read-Expression $annotation $locals
        } elseif ($kind -eq 'Lam') {
            $name = $binder
            $type = New-Node Hole $null
        } else { throw 'Expected a typed binder (name type)' }
        Assert-Name $name
        $locals[$name] = New-Node Var $name
        @{ Variable = $locals[$name]; Domain = $type }
    })
    New-Abstraction $kind $nodes (Read-Expression $body $locals)
}

function Read-Proof($block, $names) {
    $steps = @(Read-Commands $block)
    if (!$steps.Length) { throw 'Empty proof' }
    $binders = @()
    foreach ($step in $steps) {
        if ($step[0] -cne 'intro') { break }
        if ($step.Length -ne 2) { throw 'Expected intro name' }
        $binders += $step[1]
    }
    if ($binders.Length -ne $steps.Length - 1) { throw 'Expected a final tactic' }
    $last = $steps[-1]
    if ($last[0] -ceq 'exact' -and $last.Length -eq 2) { $body = $last[1] }
    elseif ($last[0] -ceq 'rfl' -and $last.Length -eq 1) { $body = New-Node Rfl $null }
    else { throw 'Expected exact or rfl' }
    Read-Abstraction Lam $binders $body $names
}

function Read-Case($words, $names) {
    $major = Read-Expression $words[1] $names
    $motive = New-Node Hole $null
    $info = @{ Constant = $true; Names = @(); Induct = $words[0] -ceq 'fold' }
    if ($words.Length -eq 4) {
        $result = $words[2]
        if ($result -is [array] -and $result[0] -ceq 'returns') {
            if ($result.Length -lt 4 -or $result[-2] -cne '=>') { throw 'Expected returns args => type' }
            $info.Constant = $false
            $motive = Read-Abstraction Lam $result[1..($result.Length - 3)] $result[-1] $names
        } else { $motive = Read-Expression $result $names }
    } elseif ($words.Length -ne 3) { throw 'Expected a value, optional result type and branches' }
    $branches = @(foreach ($arm in @(Read-Commands $words[-1])) {
        if ($arm.Length -lt 3 -or $arm[-2] -cne '=>') { throw 'Expected Constructor args => result' }
        $info.Names += $arm[0]
        $binders = @($arm | Select-Object -Skip 1 -First ($arm.Length - 3))
        Read-Abstraction Lam $binders $arm[-1] $names
    })
    New-Node Case $info (@($major, $motive) + $branches)
}

function Read-Expression($words, $names, [switch] $Explicit) {
    if ($words -is [Term]) { return $words }
    if ($words -is [ScriptBlockAst]) { return Read-Proof $words $names }
    if ($words -is [string]) {
        switch -CaseSensitive ($words) {
            Prop { return New-Node Sort 0 }
            Type { return New-Node Sort 1 }
            _ { return New-Node Hole $null }
        }
        $symbol = $names[$words]
        if (!$symbol) { throw "Unknown name $words" }
        if (!$Explicit -and $symbol.Kind -eq 'Const' -and $world[$symbol.Data].Kind -eq 'Def' -and
            $world[$symbol.Data].Implicit) { return New-Node Auto $symbol.Data }
        return $symbol
    }
    if ($words -isnot [array]) { throw "Invalid term $words" }
    if ($words.Length -eq 1) { return Read-Expression $words[0] $names }
    switch -CaseSensitive ($words[0]) {
        Type {
            if ($words.Length -ne 2 -or $words[1] -isnot [int] -or $words[1] -lt 0) {
                throw 'Expected a nonnegative universe level'
            }
            return New-Node Sort (1L + $words[1])
        }
        arr {
            if ($words.Length -lt 3) { throw 'Expected arr domain range' }
            $term = Read-Expression $words[-1] $names
            for ($i = $words.Length - 2; $i -gt 0; $i--) {
                $domain = Read-Expression $words[$i] $names
                $term = New-Node Pi (New-Node Var _) @($domain, $term)
            }
            return $term
        }
        pi {
            if ($words.Length -lt 3) { throw 'Expected pi (name type) body' }
            return Read-Abstraction Pi $words[1..($words.Length - 2)] $words[-1] $names
        }
        fn {
            if ($words.Length -lt 4 -or $words[-2] -cne '=>') { throw 'Expected fn args => body' }
            return Read-Abstraction Lam $words[1..($words.Length - 3)] $words[-1] $names
        }
        let {
            if ($words.Length -ne 6 -or $words[2] -cne '=' -or $words[4] -cne 'in') {
                throw 'Expected let name = value in body'
            }
            Assert-Name $words[1]
            $value = Read-Expression $words[3] $names
            $locals = $names.Clone()
            $var = $locals[$words[1]] = New-Node Var $words[1]
            $body = Read-Expression $words[5] $locals
            return New-Node Let $var @($value, $body)
        }
        { $_ -cin 'fold', 'match' } { return Read-Case $words $names }
        default {
            $head = Read-Expression $words[0] $names
            $arguments = foreach ($word in $words[1..($words.Length - 1)]) {
                Read-Expression $word $names
            }
            return New-Application $head $arguments
        }
    }
}

function Add-Family($names, $name, $binders, $annotation, $block) {
    $signature = Read-Abstraction Pi $binders $annotation $names
    $family = New-Family $name (Get-Checked $signature).Term $binders.Length
    $names.Add($name, $family)
    $locals = $names.Clone()
    $scope = @{}
    foreach ($param in $world[$family.Data].Parameters) {
        $scope[$param.Variable] = $param.Domain
        $locals[$param.Variable.Data] = $param.Variable
    }
    $ctors = @()
    foreach ($line in @(Read-Commands $block)) {
        Assert-Name $line[0]
        if ($line.Length -lt 3 -or $line[-2] -cne ':') { throw 'Expected constructor result type' }
        $fields = @($line | Select-Object -Skip 1 -First ($line.Length - 3))
        $type = Read-Abstraction Pi $fields $line[-1] $locals
        $type = (Get-Checked $type -scope $scope).Term
        $ctor = New-Constructor $family $line[0] $type $ctors.Length
        $names.Add($line[0], $ctor.Ref)
        $ctors += $ctor
    }
    $world[$family.Data].Constructors = $ctors
}

function Invoke-DT([scriptblock] $Program) {
    # Private to this invocation. Local let values shadow this empty environment.
    $definitions = @{}
    $world = @{}
    $names = [hashtable]::new([StringComparer]::Ordinal)
    foreach ($line in @(Read-Commands $Program.Ast)) {
        if ($line.Length -lt 2) { throw "Missing argument to $($line[0])" }
        $command, $name = $line[0], $line[1]
        if ($command -cin 'check','run' -and $line.Length -eq 2) {
            $checked = Get-Checked (Read-Expression $name $names -Explicit)
            if ($command -ceq 'check') { (Get-Head $checked.Type).ToString() }
            else { Invoke-Core $checked.Term $world }
            continue
        }
        if ($command -cnotin 'type','let' -or $line.Length -lt 4 -or $line[-2] -cne '=') {
            throw 'Expected type, let, check or run'
        }
        Assert-Name $name
        $annotated = $line.Length -ge 6 -and $line[-4] -ceq ':'
        $count = $line.Length - 4 - 2 * [int]$annotated
        $binders = @($line | Select-Object -Skip 2 -First $count)
        if ($command -ceq 'type') {
            if (!$annotated) { throw 'Expected an inductive family signature' }
            Add-Family $names $name $binders $line[-3] $line[-1]
            continue
        }
        $goal = if ($annotated) {
            $signature = Read-Abstraction Pi $binders $line[-3] $names
            $type = (Get-Checked $signature).Term
            $null = Get-Sort $type @{}
            $type
        }
        $body = Read-Abstraction Lam $binders $line[-1] $names
        $checked = Get-Checked $body $goal -Generalize
        $symbol = [Symbol]::new($name, @())
        $world.Add($symbol, @{
            Kind = 'Def'
            Type = $goal ?? $checked.Type
            Body = $checked.Term
            Implicit = $checked.Implicit
        })
        $names.Add($name, (New-Node Const $symbol))
    }
}

Export-ModuleMember -Function Invoke-DT
