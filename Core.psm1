#requires -Version 7.5
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

# A constant identifies one checked instance. Declarations live in the
# program's environment. Names are for display and source lookup only.
class Symbol {
    [string] $Name
    [long[]] $Levels

    Symbol($name, $levels) {
        $this.Name = $name
        $this.Levels = $levels
    }

    [string] ToString() { return $this.Name }
}

# Only elaboration cells are assignable. A checked tree never contains one.
class Hole {
    [object[]] $Locals
    [object] $Solution
    [bool] $General

    Hole($locals, $general) {
        $this.Locals = $locals
        $this.General = $general
    }
}

class Recursor {
    [Symbol] $Family
    [bool] $Induct

    Recursor([Symbol] $family, [bool] $induct) {
        $this.Family = $family
        $this.Induct = $induct
    }
}

# A binder holds a variable node, its domain (or let value) and its body.
# Only the body is in scope. Applications associate to the left.
class Term {
    [string] $Kind
    [object] $Data
    [Term[]] $Kids

    Term($kind, $data, [Term[]] $kids) {
        $this.Kind = $kind
        $this.Data = $data
        $this.Kids = $kids
        if ($this.Binds() -and ($data.Kind -ne 'Var' -or $kids.Length -ne 2)) {
            throw "Invalid $kind binder"
        }
    }

    [bool] Binds() { return $this.Kind -in 'Lam','Pi','Let' }

    [bool] Contains([Term] $needle) {
        if ($this -eq $needle) { return $true }
        if ($this.Kind -eq 'Const' -and $needle.Kind -eq 'Const') { return $this.Data -eq $needle.Data }
        foreach ($child in $this.Kids) {
            if ($child.Contains($needle)) { return $true }
        }
        return $false
    }

    # A meta occurrence carries the images of its original locals. Opening
    # a binder substitutes into these arguments even before the hole is solved.
    [Term] Copy([hashtable] $map, [bool] $seal) {
        if ($map.ContainsKey($this)) { return $map[$this] }
        if ($this.Kind -eq 'Meta') {
            if ($this.Data.Solution) {
                $subst = $map.Clone()
                for ($i = 0; $i -lt $this.Kids.Length; $i++) {
                    $subst[$this.Data.Locals[$i]] = $this.Kids[$i].Copy($map, $seal)
                }
                return $this.Data.Solution.Copy($subst, $seal)
            }
            if ($seal) { throw 'Unsolved hole. Supply a type or argument.' }
        }
        if (!$this.Kids.Length) { return $this }
        $payload = $this.Data
        $parts = [Term[]]::new($this.Kids.Length)
        $parts[0] = $this.Kids[0].Copy($map, $seal)
        if ($this.Binds()) {
            $payload = [Term]::new('Var', $this.Data.Data, @())
            $map = $map.Clone()
            $map[$this.Data] = $payload
        }
        for ($i = 1; $i -lt $parts.Length; $i++) {
            $parts[$i] = $this.Kids[$i].Copy($map, $seal)
        }
        return [Term]::new($this.Kind, $payload, $parts)
    }

    [Term] Open([Term] $argument) {
        return $this.Kids[1].Copy(@{ ($this.Data) = $argument }, $false)
    }

    [string] Format([hashtable] $names) {
        $parts = $this.Kids
        if ($this.Binds()) {
            $domain = $parts[0].Format($names)
            $names = $names.Clone()
            $name = $this.Data.Data
            while ($names.ContainsValue($name)) { $name += "'" }
            $names[$this.Data] = $name
            $body = $parts[1].Format($names)
            switch ($this.Kind) {
                Pi { return "(pi ($name $domain) $body)" }
                Lam { return "(fn ($name $domain) => $body)" }
                Let { return "(let $name = $domain in $body)" }
            }
        }
        switch ($this.Kind) {
            Sort {
                if (!$this.Data) { return 'Prop' }
                if ($this.Data -eq 1) { return 'Type' }
                return "(Type $($this.Data - 1))"
            }
            Var { return $names[$this] ?? $this.Data }
            Meta { return '_' }
            Const { return $this.Data.Name }
        }
        $items = foreach ($part in $parts) { $part.Format($names) }
        if ($this.Kind -eq 'App') { return "($($items -join ' '))" }
        return "($($this.Kind) $($items -join ' '))"
    }

    [string] ToString() { return $this.Format(@{}) }
}

function New-Node($kind, $data, [Term[]] $kids = @()) {
    [Term]::new($kind, $data, $kids)
}

function New-Application([Term] $head, [Term[]] $arguments) {
    foreach ($argument in $arguments) {
        $head = New-Node App $null @($head, $argument)
    }
    $head
}

function Get-Spine($term) {
    $arguments = [Collections.Generic.Stack[Term]]::new()
    while ($term.Kind -eq 'App') {
        $arguments.Push($term.Kids[1])
        $term = $term.Kids[0]
    }
    @{ Head = $term; Arguments = $arguments.ToArray() }
}

# Each domain in a telescope can use the preceding variables.
function New-Abstraction($kind, $binders, $body) {
    for ($i = $binders.Length - 1; $i -ge 0; $i--) {
        $binder = $binders[$i]
        $body = New-Node $kind $binder.Variable @($binder.Domain, $body)
    }
    $body
}

function Get-Telescope($type) {
    $binders = @()
    while ($type.Kind -eq 'Pi') {
        $binders += @{ Variable = $type.Data; Domain = $type.Kids[0] }
        $type = $type.Kids[1]
    }
    @{ Binders = $binders; Tail = $type }
}
