# Each row keeps the constructor tests that are still needed, in order.
# Variables are aliases for the matched field. A wildcard adds no test.
function Add-Pattern($row, $value, $words) {
    $name = $words[0].Extent.Text
    $site.Current = $words[0].Extent
    if ($words.Count -eq 1 -and $name -eq '_') { return }
    if ($words.Count -eq 1 -and $name.StartsWith('$')) {
        Assert-Local $name
        if ($row.Bound.ContainsKey($name)) { throw "Duplicate pattern variable $name" }
        $row.Bound[$name] = $true
        $row.Names[$name] = $value
        return
    }
    $ref = $row.Names[$name]
    if (!$ref -or $ref.Kind -ne 'Const' -or $world[$ref.Data].Kind -ne 'Ctor') { throw "Unknown constructor $name" }
    $row.Tests.Add($value, $words)
}

function Add-Columns($row, $values, $patterns) {
    if ($values.Count -ne $patterns.Count) { throw 'Wrong number of patterns' }
    for ($i = 0; $i -lt $values.Count; $i++) {
        $p = $patterns[$i]
        $words = if ($p -is [ParenExpressionAst]) { Read-Words $p.Pipeline } else { ,@($p) }
        Add-Pattern $row $values[$i] $words
    }
}

function Read-Rows($arms, $columns, $names) {
    foreach ($arm in $arms) {
        $arrow = Find-Separator $arm '=>' 1
        $row = @{
            Source = @{ Used = $false; Tag = $arm[0].Extent.Text }
            Names = $names.Clone()
            Bound = [hashtable]::new([StringComparer]::Ordinal)
            Tests = [ordered]@{}
            Body = $arm[($arrow + 1)..($arm.Count - 1)]
        }
        $patterns = $arm[0..($arrow - 1)]
        if ($patterns[0].Extent.Text -ceq 'case') {
            Add-Columns $row $columns @($patterns | Select-Object -Skip 1)
        } elseif ($columns.Count -gt 1) { Add-Columns $row $columns $patterns }
        else { Add-Pattern $row $columns[0] $patterns }
        $row
    }
}

# A constructor determines the family of an unannotated argument.
# Only ordinary ML parameters can be inferred without index constraints.
function Resolve-Scrutinee($head, $rows, $column) {
    foreach ($row in $rows) {
        $test = $row.Tests[$column]
        if (!$test) { continue }
        $symbol = $world[$row.Names[$test[0].Extent.Text].Data].Parent
        $info = $world[$symbol]
        if ($symbol.Levels.Length -or $info.Arity -ne $info.Parameters.Length) { break }
        $argsAt = foreach ($param in $info.Parameters) {
            if ($param.Domain.Kind -ne 'Sort' -or $param.Domain.Data -ne 1) { throw 'Annotate the matched parameter' }
            $hole = New-Hole $head.Kids $true
            $hole.Data.Small = $true
            $hole
        }
        Resolve-Equation $head (New-Application (New-Node Const $symbol) $argsAt)
        break
    }
}

# Specialize the rows for each constructor, preserving first-match order.
# Defer the next split until the types of the fields are in scope.
function Get-PatternArms($surface, $column, $plan) {
    $rows = $surface.Rows
    $tags = @($plan.Branches.ForEach({ $_.Ref.Data.Name }))
    foreach ($row in $rows) {
        $test = $row.Tests[$column]
        if ($test -and $test[0].Extent.Text -cnotin $tags) { throw "Unexpected branch $($test[0])" }
    }
    foreach ($ctor in $plan.Branches) {
        $tag = $ctor.Ref.Data.Name
        $fields = @(foreach ($i in $ctor.Fields) { New-Node Var field })
        $params = $fields
        $rec = $surface.Rec
        $rename = @{}
        if ($rec) {
            # The major in the source body denotes this step's constructor.
            $rename[$column] = New-Application $ctor.Ref ($plan.Params + $fields)
            $children = @{}
            foreach ($edge in $ctor.Recursive) {
                $ih = New-Node Var ih
                if (!$edge.Function -and !$edge.Target) { $children[$params[$edge.Index]] = $ih }
                $params += $ih
            }
            foreach ($arg in $rec.Vary) {
                $rename[$arg] = New-Node Var $arg.Data
                $params += $rename[$arg]
            }
        }
        $selected = @(foreach ($row in $rows) {
            $test = $row.Tests[$column]
            if ($test -and $test[0].Extent.Text -cne $tag) { continue }
            $next = $row.Clone()
            $next.Specific = [bool]$test
            $next.Bound = $row.Bound.Clone()
            $next.Names = $row.Names.Clone()
            $next.Tests = [ordered]@{}
            if ($rec) {
                foreach ($key in $row.Names.psbase.Keys) {
                    $alias = $rename[$row.Names[$key]]
                    if ($alias) { $next.Names[$key] = $alias }
                }
                $next.Names[$rec.Name] = New-Node Self @{ Rec = $rec; Children = $children }
            }
            if ($test) { Add-Columns $next $fields @($test | Select-Object -Skip 1) }
            foreach ($key in $row.Tests.Keys) {
                if ($key -ne $column) { $next.Tests.Add(($rename[$key] ?? $key), $row.Tests[$key]) }
            }
            $next
        })
        if (!$selected.Length) { continue }
        $first = $selected[0]
        if (!$first.Tests.Count -and $selected.Length -gt 1 -and $selected[1].Tests.Count -eq 0 -and
            $selected[1].Specific) { throw "Expected branch $tag only once" }
        if (!$first.Tests.Count) {
            $first.Source.Used = $true
            $body = Read-Form $first.Body $first.Names
        } else {
            $inner = $surface.Clone()
            $inner.Rows = $selected
            $inner.Root = $false
            $inner.Rec = $null
            $inner.Induct = $false
            $inner.Arms = [hashtable]::new([StringComparer]::Ordinal)
            $inner.Constant = $true
            $inner.Refine = $false
            $major = @($first.Tests.Keys)[0]
            $body = New-Node Case $inner @($major, (New-Node Hole $null))
        }
        for ($i = $params.Length - 1; $i -ge 0; $i--) {
            $body = New-Node Lam $params[$i] @((New-Node Hole $null), $body)
        }
        $surface.Arms.Add($tag, $body)
    }
}

# A recursive definition folds its first matched parameter. The motive
# returns a function of the other value arguments, so an accumulator can
# change on each step. Type parameters and implicit arguments stay fixed.
function Set-Recursion($body, $name, $params, $skip) {
    if ($body.Kind -ne 'Case' -or $body.Data.Induct -or !$body.Data.Constant) {
        throw 'Expected a structural match after let rec'
    }
    $explicit = @($params | Select-Object -Skip $skip)
    $argsAt = @($explicit.ForEach('Variable'))
    $major = $body.Kids[0]
    $index = [array]::IndexOf($argsAt, $major)
    if ($index -lt 0) { throw 'Match a parameter of the recursive function' }
    $vary = @(foreach ($param in $explicit) {
        if ($param.Variable -ne $major -and $param.Domain.Kind -ne 'Sort') { $param.Variable }
    })
    $body.Data.Induct = $true
    $body.Data.Rec = @{ Name = $name; Args = $argsAt; Index = $index; Vary = $vary }
}

function Expand-RecursiveCall($call) {
    $self = $call.Head.Data
    $rec = $self.Rec
    $values = $call.Arguments
    if ($values.Length -ne $rec.Args.Length) { throw 'Expected a fully applied recursive call' }
    $ih = $self.Children[$values[$rec.Index]]
    if (!$ih) { throw 'Recursive call must decrease on a direct constructor field' }
    $remaining = foreach ($i in 0..($values.Length - 1)) {
        if ($rec.Args[$i] -in $rec.Vary) { $values[$i] }
        elseif ($i -ne $rec.Index -and $values[$i] -ne $rec.Args[$i]) { throw 'Changed fixed parameter' }
    }
    New-Application $ih $remaining
}
