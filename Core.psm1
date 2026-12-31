#requires -Version 7.5
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

class ProofFailure : System.Exception {
    ProofFailure([string] $message) : base($message) {}
}

class Level {
    [string] $Op
    [object] $Left
    [object] $Right

    [string] ToString() {
        if ($this.Op -eq 'param') { return $this.Left }
        if ($this.Op -eq 'succ') { return "(succ $($this.Left))" }
        return "($($this.Op) $($this.Left) $($this.Right))"
    }
}

# A symbol identifies one checked universe instance of a declaration.
class Symbol {
    [string] $Name
    [object[]] $Levels
    [Symbol] $Origin
    [int] $Implicit
    [int] $Omitted

    Symbol($name, $levels) {
        $this.Name = $name
        $this.Levels = $levels
        $this.Origin = $this
    }

    [string] ToString() { return $this.Name }
}

# Only elaboration can assign holes. Checked terms contain none.
class Hole {
    [object[]] $Locals
    [object] $Solution
    [bool] $General
    [int] $Depth
    [bool] $Small             # Constrained to Type by a data parameter
}

class Recursor {
    [Symbol] $Family
    [bool] $Induct
    [int] $Focus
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

    [bool] Mentions([Symbol[]] $symbols) {
        if ($this.Kind -eq 'Const') { return $this.Data -in $symbols }
        foreach ($child in $this.Kids) {
            if ($child.Mentions($symbols)) { return $true }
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
        if ($this.Binds()) {
            $domain = $this.Kids[0].Copy($map, $seal)
            $var = [Term]::new('Var', $this.Data.Data, @())
            $map = $map.Clone()
            $map[$this.Data] = $var
            $body = $this.Kids[1].Copy($map, $seal)
            return [Term]::new($this.Kind, $var, @($domain, $body))
        }
        $parts = foreach ($child in $this.Kids) { $child.Copy($map, $seal) }
        return [Term]::new($this.Kind, $this.Data, $parts)
    }

    [Term] Open([Term] $argument) {
        return $this.Kids[1].Copy(@{ ($this.Data) = $argument }, $false)
    }

    [string] Format([hashtable] $names) {
        $parts = $this.Kids
        if ($this.Binds()) {
            $domain = $parts[0].Format($names)
            $names = $names.Clone()
            $name = [string]$this.Data.Data
            if ($name -eq '_' -and $this.Kind -eq 'Pi') { return "(arr $domain $($parts[1].Format($names)))" }
            if ($name -eq '_') { $name = '$x' }
            elseif (!$name.StartsWith('$')) { $name = '$' + $name }
            while ($names.ContainsValue($name)) { $name += '1' }
            $names[$this.Data] = $name
            $body = $parts[1].Format($names)
            switch ($this.Kind) {
                Pi { return "(pi (arg $name : $domain) $body)" }
                Lam { return "(fn (arg $name : $domain) => $body)" }
                Let { return "(let $name = $domain in $body)" }
            }
        }
        switch ($this.Kind) {
            Sort {
                if ($this.Data -is [Level]) { return "(Sort $($this.Data))" }
                if (!$this.Data) { return 'Prop' }
                if ($this.Data -eq 1) { return 'Type' }
                return "(Type $($this.Data - 1))"
            }
            Var { return $names[$this] ?? $this.Data }
            Meta { return '_' }
            Const {
                if ($names['explicit'] -and $this.Data.Levels.Length) {
                    return "(at $($this.Data.Name) $($this.Data.Levels -join ' '))"
                }
                return $this.Data.Name
            }
        }
        if ($this.Kind -eq 'App') {
            $app = Get-Spine $this
            $parts = @($app.Head) + $app.Arguments
        }
        $items = foreach ($part in $parts) { $part.Format($names) }
        if ($names['explicit'] -and $this.Kind -eq 'Elim') {
            $op = $this.Data.Induct ? 'fold' : 'match'
            return "($op $($this.Data.Family) $($this.Data.Focus) $($items -join ' '))"
        }
        if ($this.Kind -eq 'App') {
            if ($items[0] -match '^[($]') { $items[0] = '& ' + $items[0] }
            return "($($items -join ' '))"
        }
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

function Get-Telescope($type, $arguments = $null) {
    # Opening a telescope freshens its binders, even without parameters.
    if ($null -ne $arguments -and !$arguments.Length) { $type = $type.Copy(@{}, $false) }
    foreach ($argument in $arguments) { $type = $type.Open($argument) }
    $binders = @()
    while ($type.Kind -eq 'Pi') {
        $binders += @{ Variable = $type.Data; Domain = $type.Kids[0] }
        $type = $type.Kids[1]
    }
    @{ Binders = $binders; Tail = $type }
}
