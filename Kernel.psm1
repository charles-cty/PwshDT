using module ./Core.psm1
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

# Compute only enough to expose the outer constructor of a type.
function Get-Head($term) {
    while ($true) {
        switch ($term.Kind) {
            Meta { if (!$term.Value) { return $term }; $term = $term.Value }
            Def  { $term = $term.Value }
            Let  { $term = $term.Open($term.Kids[0]) }
            App {
                $fn = Get-Head $term.Kids[0]
                if ($fn.Kind -ne 'Lam') {
                    return New-Node App $null @($fn, $term.Kids[1])
                }
                $term = $fn.Open($term.Kids[1])
            }
            { $_ -in 'Match', 'Fold' } {
                $major = Get-Spine (Get-Head $term.Kids[0])
                $ctor = $major.Head
                if ($ctor.Kind -ne 'Ctor') { return $term }
                $branch = $term.Kids[2 + $ctor.Info.Tag]
                $fields = @($major.Arguments | Select-Object -Skip $ctor.Info.Offset)
                $termArgs = $fields
                if ($term.Kind -eq 'Fold') {
                    foreach ($index in $ctor.Info.Recursive) {
                        $call = $term.Kids.Clone()
                        $call[0] = $fields[$index]
                        $termArgs += New-Node Fold $term.Data $call
                    }
                }
                $term = New-Application $branch $termArgs
            }
            default { return $term }
        }
    }
}

# A hole can refer only to locals in scope at its creation. Lower the
# levels of other holes in its solution so a later link cannot escape.
function Limit-Level($term, $hole, $bound = @{}) {
    if ($term -eq $hole) { throw 'Occurs check failed' }
    if ($term.Kind -eq 'Meta') {
        $term.Data = [Math]::Min([int]$term.Data, [int]$hole.Data)
    }
    if ($term.Kind -eq 'Var' -and !$bound[$term] -and $term.Info.Level -gt $hole.Data) {
        throw "Variable $term escapes its scope"
    }
    if ($term.Data -is [Term]) {
        Limit-Level $term.Kids[0] $hole $bound
        $bound = $bound.Clone()
        $bound[$term.Data] = $true
        Limit-Level $term.Kids[1] $hole $bound
    } else {
        foreach ($child in $term.Kids) { Limit-Level $child $hole $bound }
    }
}

# On closed Core terms this is conversion. During elaboration it also
# solves holes. Only the second pass can admit a definition.
function Assert-Equal($left, $right) {
    if ($left -eq $right) { return }
    $left = Get-Head $left
    $right = Get-Head $right
    if ($left -eq $right) { return }
    if ($left.Kind -eq 'Meta' -or $right.Kind -eq 'Meta') {
        if ($right.Kind -eq 'Meta') { $left, $right = $right, $left }
        $solution = $right.Copy(@{}, $false)
        Limit-Level $solution $left
        $left.Value = $solution
        return
    }
    if ($left.Kind -eq $right.Kind) {
        switch ($left.Kind) {
            Sort { if ($left.Data -eq $right.Data) { return } }
            { $_ -in 'Lam', 'Pi' } {
                Assert-Equal $left.Kids[0] $right.Kids[0]
                Assert-Equal $left.Kids[1] ($right.Open($left.Data))
                return
            }
            { $_ -in 'App', 'Match', 'Fold' } {
                if ($left.Kids.Length -ne $right.Kids.Length) { break }
                for ($i = 0; $i -lt $left.Kids.Length; $i++) {
                    Assert-Equal $left.Kids[$i] $right.Kids[$i]
                }
                return
            }
        }
    }
    throw "Type mismatch. Got $left, expected $right"
}

function Get-Sort($term, $scope) {
    $sort = Get-Head (Get-TermType $term $scope)
    if ($sort.Kind -ne 'Sort') { throw "Expected a type, got $term of type $sort" }
    $sort.Data
}

function Add-Local($scope, $variable, $type) {
    $locals = $scope.Clone()
    $locals.Add($variable, $type)
    $variable.Info = @{ Level = $locals.Count }
    $locals
}

# Only inferred types can become implicit parameters. An explicit hole
# in a proof or a value must have a solution before the second pass.
function New-TypeHole($level) {
    $hole = New-Node Meta $level
    $hole.Type = New-Node Sort 1
    $hole
}

function Get-TermType($term, $scope, $expected = $null) {
    $parts = $term.Kids
    $actual = switch ($term.Kind) {
        Var {
            if (!$scope[$term]) { throw "Unbound variable $term" }
            $scope[$term]
        }
        { $_ -in 'Def', 'Family', 'Ctor' } { $term.Type }
        Sort { New-Node Sort ($term.Data + 1) }
        Pi {
            $domain = Get-Sort $parts[0] $scope
            $locals = Add-Local $scope $term.Data $parts[0]
            $range = Get-Sort $parts[1] $locals
            # Prop is impredicative. All other products use max.
            if ($range) { $range = [Math]::Max($domain, $range) }
            New-Node Sort $range
        }
        Lam {
            $goal = if ($expected) { Get-Head $expected }
            if ($goal -and $goal.Kind -ne 'Pi') { throw "Expected a function type, got $goal" }
            if ($parts[0].Kind -eq 'Meta') {
                if ($goal) { $parts[0] = $goal.Kids[0] }
                else { $parts[0] = New-TypeHole $scope.Count }
            } else {
                $null = Get-Sort $parts[0] $scope
                if ($goal) { Assert-Equal $parts[0] $goal.Kids[0] }
            }
            $locals = Add-Local $scope $term.Data $parts[0]
            $target = if ($goal) { $goal.Open($term.Data) }
            $body = Get-TermType $parts[1] $locals $target
            New-Node Pi $term.Data @($parts[0], $body)
        }
        App {
            $fn = Get-Head (Get-TermType $parts[0] $scope)
            if ($fn.Kind -eq 'Meta') {
                $argsType = (New-TypeHole $fn.Data), (New-TypeHole $fn.Data)
                $fn.Value = New-Node Pi (New-Node Var _) $argsType
                $fn = $fn.Value
            }
            if ($fn.Kind -ne 'Pi') { throw "Cannot apply $($parts[0]) of type $fn" }
            $null = Get-TermType $parts[1] $scope $fn.Kids[0]
            $fn.Open($parts[1])
        }
        Let {
            $type = Get-TermType $parts[0] $scope
            $locals = Add-Local $scope $term.Data $type
            $result = Get-TermType $parts[1] $locals
            $result.Copy(@{ ($term.Data) = $parts[0] }, $false)
        }
        Meta {
            if (!$expected) { throw 'Cannot infer a hole without an expected type' }
            $term.Data = $scope.Count
            $expected
        }
        { $_ -in 'Match', 'Fold' } { Get-CaseType $term $scope $expected }
        default { throw "Unknown term $($term.Kind)" }
    }
    if ($expected) { Assert-Equal $actual $expected }
    $actual
}

function Get-TypeHoles($term) {
    if ($term.Kind -eq 'Meta' -and $term.Type) { $term }
    foreach ($part in $term.Kids) { Get-TypeHoles $part }
}

function Get-Checked($term, $expected = $null, [switch] $Generalize) {
    $inferred = Get-TermType $term @{} $expected
    $implicit = 0
    if ($Generalize -and !$expected) {
        # A top-level let has no outer locals. Abstract each remaining
        # type variable once, then check the resulting explicit function.
        foreach ($hole in @(Get-TypeHoles ($inferred.Copy(@{}, $false)))) {
            if ($hole.Value) { continue }
            $implicit++
            $hole.Value = New-Node Var "T$implicit"
            $term = New-Node Lam $hole.Value @($hole.Type, $term)
        }
    }
    $core = $term.Copy(@{}, $true)
    $type = Get-TermType $core @{} $expected
    @{ Term = $core; Type = $type; Implicit = $implicit }
}

# Peel a telescope of dependent arguments. The tail and every later
# domain still refer to the variables of the earlier binders.
function Get-Telescope($type) {
    $binders = @()
    while ($type.Kind -eq 'Pi') {
        $binders += $type
        $type = $type.Kids[1]
    }
    @{ Binders = $binders; Tail = $type }
}

function New-Family($name, $signature, $offset) {
    $checked = Get-Checked $signature
    $tel = Get-Telescope $checked.Term
    if ($tel.Tail.Kind -ne 'Sort') { throw 'An inductive family must end in a sort' }
    $family = New-Node Family $name
    $family.Type = $checked.Term
    $family.Info = @{
        Offset = $offset
        Arity = $tel.Binders.Length
        Sort = $tel.Tail.Data
        Constructors = $null
    }
    $family
}

function Assert-FamilyUse($family, $params, $type) {
    $app = Get-Spine $type
    if ($app.Head -ne $family -or $app.Arguments.Length -ne $family.Info.Arity) {
        throw "Expected a fully applied $family in a strictly positive position"
    }
    for ($i = 0; $i -lt $params.Length; $i++) {
        if ($app.Arguments[$i] -ne $params[$i]) { throw "Nonuniform parameter of $family" }
    }
    foreach ($argument in $app.Arguments) {
        if ($argument.Contains($family)) { throw "Recursive occurrence in an index of $family" }
    }
}

function New-Constructor($family, $name, $signature, $tag) {
    $checked = Get-Checked $signature
    $tel = Get-Telescope $checked.Term
    $scope = @{}
    $params = @()
    $recursive = @()
    $offset = $family.Info.Offset
    foreach ($binder in $tel.Binders) {
        $field = $binder.Kids[0]
        $level = Get-Sort $field $scope
        if ($params.Length -lt $offset) {
            $params += $binder.Data
        } else {
            if ($family.Info.Sort -and $level -gt $family.Info.Sort) {
                throw "Constructor field $field exceeds the universe of $family"
            }
            # Accept only direct recursive fields. This also rejects hidden
            # negative occurrences in arguments to earlier definitions.
            if ($field.Contains($family)) {
                Assert-FamilyUse $family $params $field
                $recursive += $scope.Count - $offset
            }
        }
        $scope = Add-Local $scope $binder.Data $field
    }
    Assert-FamilyUse $family $params $tel.Tail
    $ctor = New-Node Ctor $name
    $ctor.Type = $checked.Term
    $ctor.Info = @{ Tag = $tag; Offset = $offset; Recursive = $recursive; Arity = $scope.Count }
    $ctor
}

function Get-Specialization($type, $arguments) {
    foreach ($argument in $arguments) { $type = $type.Open($argument) }
    Get-Telescope $type
}

# The motive takes the indices, then the value. A branch must produce
# the motive at the indices returned by its own constructor.
function Get-MotiveResult($motive, $offset, $type, $value) {
    $indices = @((Get-Spine $type).Arguments | Select-Object -Skip $offset)
    New-Application $motive ($indices + $value)
}

function Get-BranchType($ctor, $params, $motive, $fold) {
    $tel = Get-Specialization $ctor.Type $params
    $fields = $tel.Binders
    $arguments = @(foreach ($field in $fields) { $field.Data })
    $value = New-Application $ctor ($params + $arguments)
    $result = Get-MotiveResult $motive $params.Length $tel.Tail $value
    if ($fold) {
        foreach ($i in $ctor.Info.Recursive) {
            $field = $fields[$i]
            $ih = Get-MotiveResult $motive $params.Length $field.Kids[0] $field.Data
            $fields += New-Node Pi (New-Node Var ih) @($ih, $result)
        }
    }
    for ($i = $fields.Length - 1; $i -ge 0; $i--) {
        $result = New-Node Pi $fields[$i].Data @($fields[$i].Kids[0], $result)
    }
    $result
}

function Get-CaseType($term, $scope, $expected) {
    $parts = $term.Kids
    $type = Get-Head (Get-TermType $parts[0] $scope)
    $app = Get-Spine $type
    $family = $app.Head
    $info = $family.Info
    if ($family.Kind -ne 'Family' -or $null -eq $info.Constructors) {
        throw "Cannot eliminate $type"
    }
    $ctors = $info.Constructors
    $term.Data.Constructors = $ctors
    if ($parts.Length -ne 2 + $ctors.Length) { throw "Incomplete branches for $family" }
    $params = @($app.Arguments | Select-Object -First $info.Offset)
    $indices = (Get-Specialization $family.Type $params).Binders
    $variables = @(foreach ($index in $indices) { $index.Data })
    $major = New-Application $family ($params + $variables)
    $domains = @(foreach ($index in $indices) { $index.Kids[0] }) + $major

    if ($term.Data.Constant) {
        if ($parts[1].Kind -eq 'Meta') {
            if (!$expected) { throw 'Supply a result type for this match' }
            $parts[1] = $expected
        }
        for ($i = $domains.Length - 1; $i -ge 0; $i--) {
            $parts[1] = New-Node Lam (New-Node Var _) @((New-Node Meta 0), $parts[1])
        }
        $term.Data.Constant = $false
    }
    $locals = $scope
    $body = $parts[1]
    $map = @{}
    foreach ($domain in $domains) {
        if ($body.Kind -ne 'Lam') { throw 'Wrong number of motive arguments' }
        $domain = $domain.Copy($map, $false)
        if ($body.Kids[0].Kind -eq 'Meta') { $body.Kids[0] = $domain }
        $null = Get-Sort $body.Kids[0] $locals
        Assert-Equal $body.Kids[0] $domain
        $locals = Add-Local $locals $body.Data $domain
        if ($map.Count -lt $indices.Length) { $map[$variables[$map.Count]] = $body.Data }
        $body = $body.Kids[1]
    }
    $level = Get-Sort $body $locals
    if (!$info.Sort -and $level -and $ctors.Length) {
        if ($ctors.Length -gt 1 -or $ctors[0].Info.Arity -gt $info.Offset) {
            throw 'Cannot eliminate this proposition into data'
        }
    }
    for ($i = 0; $i -lt $ctors.Length; $i++) {
        $ctor = $ctors[$i]
        if ($term.Data.Names[$i] -cne $ctor.Data) { throw "Expected branch $ctor" }
        $goal = Get-BranchType $ctor $params $parts[1] ($term.Kind -eq 'Fold')
        $null = Get-TermType $parts[2 + $i] $scope $goal
    }
    Get-MotiveResult $parts[1] $info.Offset $type $parts[0]
}
