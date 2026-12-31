#requires -Version 7.5
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

# A variable is identified by its node. Its name is only for display.
# Pi and Lam store the variable in Data and the domain and body in Kids.
class Term {
    [string] $Kind
    [object] $Data
    [Term[]] $Kids
    [Term] $Type                 # Checked signature of a global
    [Term] $Value                # Definition or solution of a hole
    [hashtable] $Info            # Family or constructor layout

    Term($kind, $data, [Term[]] $kids) {
        $this.Kind = $kind
        $this.Data = $data
        $this.Kids = $kids
    }

    [bool] Contains([Term] $needle) {
        if ($this -eq $needle) { return $true }
        foreach ($child in $this.Kids) {
            if ($child.Contains($needle)) { return $true }
        }
        return $false
    }

    # Freshen binders during substitution. A copied open term can later
    # occur under another copy of the same binder.
    [Term] Copy([hashtable] $map, [bool] $seal) {
        if ($this.Kind -eq 'Meta') {
            if ($this.Value) { return $this.Value.Copy($map, $seal) }
            if ($seal) { throw 'Unsolved hole. Supply a type or argument.' }
        }
        if ($this.Kind -eq 'Var' -and $map.ContainsKey($this)) { return $map[$this] }
        if (!$this.Kids.Length) { return $this }
        $node = [Term]::new($this.Kind, $this.Data, [Term[]]::new($this.Kids.Length))
        $node.Kids[0] = $this.Kids[0].Copy($map, $seal)
        if ($this.Data -is [Term]) {
            $node.Data = [Term]::new('Var', $this.Data.Data, @())
            $node.Data.Info = $this.Data.Info
            $map = $map.Clone()
            $map[$this.Data] = $node.Data
        }
        for ($i = 1; $i -lt $this.Kids.Length; $i++) {
            $node.Kids[$i] = $this.Kids[$i].Copy($map, $seal)
        }
        return $node
    }

    [Term] Open([Term] $argument) {
        return $this.Kids[1].Copy(@{ ($this.Data) = $argument }, $false)
    }

    [string] ToString() {
        $parts = $this.Kids
        switch ($this.Kind) {
            Sort {
                if (!$this.Data) { return 'Prop' }
                if ($this.Data -eq 1) { return 'Type' }
                return "(Type $($this.Data - 1))"
            }
            App { return "($($parts[0]) $($parts[1]))" }
            Pi { return "(pi ($($this.Data) $($parts[0])) $($parts[1]))" }
            Lam { return "(fn ($($this.Data) $($parts[0])) => $($parts[1]))" }
            Let { return "(let $($this.Data) = $($parts[0]) in $($parts[1]))" }
            Meta { return '_' }
            { $_ -in 'Fold', 'Match' } { return "($_ $($parts -join ' '))" }
        }
        return [string]$this.Data
    }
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

# Split a left-associated application without reducing its arguments.
function Get-Spine($term) {
    $arguments = [Collections.Generic.Stack[Term]]::new()
    while ($term.Kind -eq 'App') {
        $arguments.Push($term.Kids[1])
        $term = $term.Kids[0]
    }
    @{ Head = $term; Arguments = $arguments.ToArray() }
}

# A telescope is a list of binders. Each domain can use earlier variables.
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
