# The checker derives a type for explicit terms only. All references
# resolve in the current program. A definition is absent from its own body.
function Add-Local($scope, $var, $type) {
    $locals = $scope.Clone()
    $locals.Add($var, $type)
    $locals
}

function Get-SortLevel($type) {
    $head = Get-Head $type
    if ($head.Kind -ne 'Sort') { throw "Expected a type, got an inhabitant of $head" }
    [long]$head.Data
}

function Get-ProductSort([long] $domain, [long] $range) {
    # The impredicative product rule applies only when the codomain is a proposition.
    if ($range) { $range = [Math]::Max($domain, $range) }
    New-Node Sort $range
}

function Get-Sort($term, $scope) {
    Get-SortLevel (Get-TermType $term $scope)
}

# A type or proof has no runtime value. Look up a family's sort directly
# so classifying Vec A n never checks the index n again.
function Test-Logical($type, $scope) {
    $head = Get-Head $type
    while ($head.Kind -eq 'Pi') {
        $scope = Add-Local $scope $head.Data $head.Kids[0]
        $head = Get-Head $head.Kids[1]
    }
    if ($head.Kind -eq 'Sort') { return $true }
    $root = (Get-Spine $head).Head
    if ($root.Kind -eq 'Const') { return $world[$root.Data].Sort -eq 0 }
    (Get-Sort $head $scope) -eq 0
}

# Optional output for one sealed tree. Never use it to skip a check.
# The tree has fresh binders. Shared leaves are constants or their bound variables.
function Get-TermType($term, $scope, $erase = $null) {
    $parts = $term.Kids
    $actual = switch ($term.Kind) {
        Var {
            if (!$scope[$term]) { throw "Unbound variable $term" }
            $scope[$term]
        }
        Const {
            if (!$world[$term.Data]) { throw "Unknown constant $term" }
            $world[$term.Data].Type
        }
        Sort {
            if ($term.Data -lt 0 -or $term.Data -ge [long]::MaxValue) { throw 'Invalid sort' }
            New-Node Sort (1L + $term.Data)
        }
        { $_ -in 'Lam','Pi' } {
            $domain = Get-Sort $parts[0] $scope
            $locals = Add-Local $scope $term.Data $parts[0]
            $body = Get-TermType $parts[1] $locals $erase
            if ($term.Kind -eq 'Lam') { New-Node Pi $term.Data @($parts[0], $body) }
            else { Get-ProductSort $domain (Get-SortLevel $body) }
        }
        App {
            $fn = Get-Head (Get-TermType $parts[0] $scope $erase)
            if ($fn.Kind -ne 'Pi') { throw "Cannot apply $($parts[0]) of type $fn" }
            Assert-Equal (Get-TermType $parts[1] $scope $erase) $fn.Kids[0]
            $fn.Open($parts[1])
        }
        Let {
            $type = Get-TermType $parts[0] $scope $erase
            $locals = Add-Local $scope $term.Data $type
            $definitions = $definitions.Clone()
            $definitions[$term.Data] = Get-Value $parts[0]
            $result = Get-TermType $parts[1] $locals $erase
            $result.Copy(@{ ($term.Data) = $parts[0] }, $false)
        }
        Elim {
            $plan = Get-Elimination (Get-TermType $parts[0] $scope $erase)
            $ctors = $plan.Info.Constructors
            if ($term.Data.Family -ne $plan.Family.Data -or $parts.Length -ne 2 + $ctors.Length) {
                throw 'Invalid eliminator'
            }
            $type = Get-TermType $parts[1] $scope
            foreach ($binder in $plan.Binders) {
                if ($type.Kind -ne 'Pi') { throw 'Invalid motive' }
                Assert-Equal $type.Kids[0] $binder.Domain
                $type = $type.Open($binder.Variable)
            }
            Assert-Elimination $plan (Get-SortLevel $type)
            foreach ($ctor in $ctors) {
                $goal = Get-BranchType $ctor $plan.Params $parts[1] $term.Data.Induct
                Assert-Equal (Get-TermType $parts[2 + $ctor.Tag] $scope $erase) $goal
            }
            Get-MotiveResult $parts[1] $plan.Params.Length $plan.Type $parts[0]
        }
        default { throw "Invalid Core node $($term.Kind)" }
    }
    if ($null -ne $erase -and (Test-Logical $actual $scope)) { $erase[$term] = $true }
    $actual
}

function New-Family($name, $signature, $offset) {
    $null = Get-Sort $signature @{}
    $tel = Get-Telescope $signature
    if ($tel.Tail.Kind -ne 'Sort') { throw 'An inductive family must end in a sort' }
    $family = New-Node Const ([Symbol]::new($name, @()))
    $world.Add($family.Data, @{
        Kind = 'Family'
        Type = $signature
        Parameters = @($tel.Binders | Select-Object -First $offset)
        Arity = $tel.Binders.Length
        Sort = $tel.Tail.Data
        Constructors = $null
    })
    $family
}

function Assert-FamilyUse($family, $params, $type) {
    $app = Get-Spine $type
    if ($app.Head -ne $family -or $app.Arguments.Length -ne $world[$family.Data].Arity) {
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
    # Use the checked family parameters for every constructor.
    $type = New-Abstraction Pi $world[$family.Data].Parameters $signature
    $null = Get-Sort $type @{}
    $tel = Get-Telescope $type
    $scope = @{}
    $params = @()
    $recursive = @()
    $offset = $world[$family.Data].Parameters.Length
    foreach ($binder in $tel.Binders) {
        $field = $binder.Domain
        $level = Get-Sort $field $scope
        if ($params.Length -lt $offset) {
            $params += $binder.Variable
        } else {
            if ($world[$family.Data].Sort -and $level -gt $world[$family.Data].Sort) {
                throw "Constructor field $field exceeds the universe of $family"
            }
            # Accept only direct recursive fields. This also rejects hidden
            # negative occurrences in arguments to earlier definitions.
            if ($field.Contains($family)) {
                Assert-FamilyUse $family $params $field
                $recursive += $scope.Count - $offset
            }
        }
        $scope = Add-Local $scope $binder.Variable $field
    }
    Assert-FamilyUse $family $params $tel.Tail
    $sym = [Symbol]::new($name, @())
    $decl = @{
        Kind = 'Ctor'
        Ref = New-Node Const $sym
        Type = $type
        Tag = $tag
        Offset = $offset
        Recursive = $recursive
        Arity = $scope.Count
    }
    $world.Add($sym, $decl)
    $decl
}

function Get-Specialization($type, $arguments) {
    if (!$arguments.Length) { $type = $type.Copy(@{}, $false) }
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
    $arguments = @(foreach ($field in $fields) { $field.Variable })
    $value = New-Application $ctor.Ref ($params + $arguments)
    $result = Get-MotiveResult $motive $params.Length $tel.Tail $value
    if ($fold) {
        foreach ($i in $ctor.Recursive) {
            $field = $fields[$i]
            $ih = Get-MotiveResult $motive $params.Length $field.Domain $field.Variable
            $fields += @{ Variable = New-Node Var ih; Domain = $ih }
        }
    }
    New-Abstraction Pi $fields $result
}

function Get-Elimination($type) {
    $type = Get-Head $type
    $app = Get-Spine $type
    $family = $app.Head
    if ($family.Kind -ne 'Const') { throw "Cannot eliminate $type" }
    $info = $world[$family.Data]
    if ($info.Kind -ne 'Family' -or $null -eq $info.Constructors -or $info.Arity -ne $app.Arguments.Length) {
        throw "Cannot eliminate $type"
    }
    $params = @($app.Arguments | Select-Object -First $info.Parameters.Length)
    $indices = (Get-Specialization $info.Type $params).Binders
    $variables = @(foreach ($index in $indices) { $index.Variable })
    $major = New-Application $family ($params + $variables)
    @{
        Type = $type
        Family = $family
        Info = $info
        Params = $params
        Binders = $indices + @{ Variable = New-Node Var major; Domain = $major }
    }
}

function Assert-Elimination($plan, $level) {
    $ctors = $plan.Info.Constructors
    if (!$plan.Info.Sort -and $level -and $ctors.Length) {
        if ($ctors.Length -gt 1 -or $ctors[0].Arity -gt $plan.Params.Length) {
            throw 'Cannot eliminate this proposition into data'
        }
    }
}
