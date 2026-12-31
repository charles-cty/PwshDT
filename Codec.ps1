# The wire format contains only explicit terms. Local references count
# binders from the inside out. Level IDs are local to a declaration block.
function Write-Level($u) {
    if ($u -isnot [Level]) {
        $writer.Write('nat')
        $writer.Write([long]$u)
        return
    }
    $writer.Write($u.Op)
    if ($u.Op -eq 'param') {
        $id = [array]::IndexOf($levels, $u)
        if ($id -lt 0) { throw "Free universe $u" }
        $writer.Write([uint16]$id)
    } else {
        Write-Level $u.Left
        if ($u.Op -ne 'succ') { Write-Level $u.Right }
    }
}

function Read-LevelData {
    $op = $reader.ReadString()
    switch -CaseSensitive ($op) {
        nat {
            $u = $reader.ReadInt64()
            if ($u -lt 0) { throw 'Negative universe' }
            $u
        }
        param {
            $index = $reader.ReadUInt16()
            if ($index -ge $levels.Length) { throw 'Invalid universe index' }
            $levels[$index]
        }
        succ { New-Level succ (Read-LevelData) }
        { $_ -cin 'max','imax' } { New-Level $op (Read-LevelData) (Read-LevelData) }
        default { throw 'Invalid universe tag' }
    }
}

# Names identify declarations because imports reject collisions. An
# instance carries only the universe arguments, never a second body.
function Write-Reference($symbol) {
    $writer.Write($symbol.Name)
    foreach ($u in $symbol.Levels) { Write-Level $u }
}

function Read-Reference {
    $name = $reader.ReadString()
    $ref = $refs[$name]
    if (!$ref) { throw "Unknown declaration $name" }
    if (!$ref.Data.Levels.Length) { return $ref }
    $argsAt = @(foreach ($u in $ref.Data.Levels) { Read-LevelData })
    Get-Instance $ref.Data $argsAt
}

function Write-Term($term, $locals = @()) {
    $writer.Write($term.Kind)
    switch ($term.Kind) {
        Sort { Write-Level $term.Data }
        Const { Write-Reference $term.Data }
        Var {
            $index = [array]::IndexOf($locals, $term)
            if ($index -lt 0) { throw "Free variable $term" }
            $writer.Write([uint16]$index)
        }
        { $term.Binds() } {
            $writer.Write([string]$term.Data.Data)
            Write-Term $term.Kids[0] $locals
            Write-Term $term.Kids[1] (@($term.Data) + $locals)
        }
        Elim {
            Write-Reference $term.Data.Family
            $writer.Write($term.Data.Induct)
            $writer.Write([uint16]$term.Data.Focus)
            $writer.Write([uint16]$term.Kids.Length)
            foreach ($part in $term.Kids) { Write-Term $part $locals }
        }
        App { foreach ($part in $term.Kids) { Write-Term $part $locals } }
        default { throw "Cannot persist $($term.Kind)" }
    }
}

function Read-Term($locals = @()) {
    $kind = $reader.ReadString()
    switch -CaseSensitive ($kind) {
        Sort { New-Node Sort (Read-LevelData) }
        Const { Read-Reference }
        Var {
            $index = $reader.ReadUInt16()
            if ($index -ge $locals.Length) { throw 'Invalid variable index' }
            $locals[$index]
        }
        { $_ -cin 'Lam','Let','Pi' } {
            $label = $reader.ReadString()
            if ($label -cnotmatch '\A\$?[A-Za-z_][A-Za-z0-9_]*\z') { throw 'Invalid binder name' }
            $x = New-Node Var $label
            $domain = Read-Term $locals
            $body = Read-Term (@($x) + $locals)
            New-Node $kind $x @($domain, $body)
        }
        App { New-Application (Read-Term $locals) (Read-Term $locals) }
        Elim {
            $family = (Read-Reference).Data
            if ($world[$family].Kind -ne 'Family') { throw 'Invalid eliminator family' }
            $rule = [Recursor]@{ Family = $family; Induct = $reader.ReadBoolean(); Focus = $reader.ReadUInt16() }
            $count = $reader.ReadUInt16()
            if ($count -lt 2) { throw 'Incomplete eliminator' }
            $kids = for ($i = 0; $i -lt $count; $i++) { Read-Term $locals }
            New-Node Elim $rule $kids
        }
        default { throw 'Invalid Core tag' }
    }
}

function Get-ParameterStack($family) {
    $stack = @($world[$family.Data].Parameters.ForEach('Variable'))
    [array]::Reverse($stack)
    return ,$stack
}

function Write-Declarations($symbols) {
    foreach ($symbol in $symbols) {
        $decl = $world[$symbol]
        if ($decl.Kind -eq 'Ctor' -or ($decl.Kind -eq 'Family' -and $symbol -ne $decl.Block[0].Family.Data)) { continue }
        $levels = $symbol.Levels
        $writer.Write($decl.Kind)
        $writer.Write([uint16]$levels.Length)
        foreach ($u in $levels) { $writer.Write([string]$u.Left) }
        if ($decl.Kind -eq 'Family') {
            $writer.Write([uint16]$decl.Block.Length)
            foreach ($item in $decl.Block) {
                $family = $item.Family.Data
                $info = $world[$family]
                $writer.Write($family.Name)
                $writer.Write([uint16]$info.Parameters.Length)
                $writer.Write([uint16]$item.Omitted)
                Write-Term $info.Type
            }
            foreach ($item in $decl.Block) {
                $locals = Get-ParameterStack $item.Family
                $writer.Write([uint16]$item.Constructors.Length)
                foreach ($ctor in $item.Constructors) {
                    $writer.Write([string]$ctor.Name)
                    Write-Term $ctor.Type $locals
                }
            }
        } else {
            $writer.Write($symbol.Name)
            $writer.Write([uint16]$symbol.Implicit)
            $writer.Write([uint16]$symbol.Omitted)
            Write-Term $decl.Type
            if ($decl.Kind -ne 'Axiom') {
                $writer.Write([bool]$decl.Noncomputable)
                Write-Term $decl.Body
            }
        }
    }
    $writer.Write('End')
}

function Read-Identifier {
    $id = $reader.ReadString()
    Assert-Name $id
    $id
}

function Read-Declarations {
    while (($kind = $reader.ReadString()) -cne 'End') {
        $count = $reader.ReadUInt16()
        $levels = @(for ($i = 0; $i -lt $count; $i++) { New-Level param (Read-Identifier) })
        if ($kind -ceq 'Family') {
            $count = $reader.ReadUInt16()
            if (!$count) { throw 'Empty mutual block' }
            $block = @(for ($i = 0; $i -lt $count; $i++) {
                $name = Read-Identifier
                $offset = $reader.ReadUInt16()
                $omitted = $reader.ReadUInt16()
                $family = New-Family $name (Read-Term) $offset
                if ($offset -gt $world[$family.Data].Arity -or $omitted -gt $offset) { throw 'Invalid parameter count' }
                $family.Data.Levels = $levels
                @{ Family = $family; Omitted = $omitted }
            })
            # Make the whole block visible only to the constructor signatures.
            foreach ($item in $block) { $refs.Add($item.Family.Data.Name, $item.Family) }
            foreach ($item in $block) {
                $locals = Get-ParameterStack $item.Family
                $count = $reader.ReadUInt16()
                $item.Constructors = @(for ($i = 0; $i -lt $count; $i++) {
                    @{ Name = Read-Identifier; Type = Read-Term $locals }
                })
            }
            Publish-Block $block $refs
        } else {
            if ($kind -cnotin 'Axiom','Def','Opaque') { throw 'Invalid declaration kind' }
            $symbol = [Symbol]::new((Read-Identifier), $levels)
            $symbol.Implicit = $reader.ReadUInt16()
            $symbol.Omitted = $reader.ReadUInt16()
            $type = Read-Term
            if ($symbol.Implicit + $symbol.Omitted -gt (Get-Telescope $type).Binders.Length) {
                throw 'Invalid implicit parameter count'
            }
            $ref = if ($kind -eq 'Axiom') { Add-Postulate $symbol $type Axiom $false }
            else {
                $marked = $reader.ReadBoolean()
                Add-Definition $symbol (Read-Term) $type $kind $marked
            }
            $refs.Add($symbol.Name, $ref)
        }
    }
}
