# The checker derives a type for explicit terms only. All references
# resolve in the current program. A definition is absent from its own body.
function Add-Local($scope, $var, $type) {
    $scope + @{ ($var) = $type }
}

function Get-SortLevel($type) {
    $head = Get-Head $type
    if ($head.Kind -ne 'Sort') { throw "Expected a type, got an inhabitant of $head" }
    $head.Data
}

function Get-ProductSort($domain, $range) {
    # The impredicative product rule applies only when the codomain is a proposition.
    New-Node Sort (New-Level imax $domain $range)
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

# The optional erasure table maps logical terms to true and singleton
# eliminations to their runtime arguments. It never authorizes a check.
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
            if ($term.Data -isnot [Level] -and $term.Data -lt 0) { throw 'Invalid sort' }
            New-Node Sort (New-Level succ $term.Data)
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
            $definitions = Add-Local $definitions $term.Data (Get-Value $parts[0])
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
            $outer = $scope
            foreach ($binder in $plan.Binders) {
                if ($type.Kind -ne 'Pi') { throw 'Invalid motive' }
                Assert-Equal $type.Kids[0] $binder.Domain
                $scope = Add-Local $scope $binder.Variable $binder.Domain
                $type = $type.Open($binder.Variable)
            }
            $level = Get-SortLevel $type
            $scope = $outer
            if ($level -and !$plan.Info.Sort -and $ctors.Length) {
                if (!$plan.Info.Singleton) { throw 'Cannot eliminate this proposition into data' }
                if ($null -ne $erase) {
                    # The proof disappears. Its data fields come from the indices
                    # of the major premise, which may themselves need erasure.
                    $erase[$term] = @(foreach ($index in $ctors[0].Fields) {
                        if ($index -lt 0) { $null }
                        else {
                            $arg = $plan.Arguments[$index]
                            $null = Get-TermType $arg $scope $erase
                            $arg
                        }
                    })
                }
            }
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

# Only the kernel extends the environment. A source definition and each
# universe specialization pass through the same admission rule.
function Add-Definition($symbol, $body, $signature = $null) {
    if ($signature) { $null = Get-Sort $signature @{} }
    $erase = @{}
    $actual = Get-TermType $body @{} $erase
    if ($signature) { Assert-Equal $actual $signature }
    $world.Add($symbol, @{
        Kind = 'Def'
        Type = $signature ?? $actual
        Body = $body
        Erase = $erase
    })
    New-Node Const $symbol
}

# A pending family may occur in its fields but cannot be eliminated.
function New-Family($name, $signature, $offset) {
    $null = Get-Sort $signature @{}
    $tel = Get-Telescope $signature
    if ($tel.Tail.Kind -ne 'Sort') { throw 'An inductive family must end in a sort' }
    if ($tel.Tail.Data -and !(Test-Bound 1 $tel.Tail.Data)) {
        throw 'Family sort must be uniformly Prop or positive'
    }
    $family = New-Node Const ([Symbol]::new($name, @()))
    $params = @($tel.Binders | Select-Object -First $offset)
    $scope = @{}
    foreach ($p in $params) { $scope[$p.Variable] = $p.Domain }
    $world.Add($family.Data, @{
        Kind = 'Family'
        Type = $signature
        Parameters = $params
        Scope = $scope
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
        if ($argument.Mentions($family.Data)) { throw "Recursive occurrence in an index of $family" }
    }
}

# Check each field once in the context of the family parameters and
# preceding fields. Do not expose any constructor until the whole block passes.
function Complete-Family($family, $constructors) {
    $info = $world[$family.Data]
    if ($null -ne $info.Constructors) { throw "Already defined $family" }
    $params = @($info.Parameters.ForEach('Variable'))
    $ctors = @()
    $info.Singleton = !$info.Sort -and $constructors.Length -eq 1
    foreach ($entry in $constructors) {
        $tel = Get-Telescope $entry.Type
        $locals = $info.Scope
        $recursive = @()
        $fields = @()
        $slot = 0
        $result = (Get-Spine $tel.Tail).Arguments
        foreach ($binder in $tel.Binders) {
            $field = $binder.Domain
            $level = Get-Sort $field $locals
            if ($info.Sort -and !(Test-Bound $level $info.Sort)) {
                throw "Constructor field $field exceeds the universe of $family"
            }
            # Only a direct recursive field can supply an induction hypothesis.
            if ($field.Mentions($family.Data)) {
                Assert-FamilyUse $family $params $field
                $recursive += $locals.Count - $params.Length
            }
            # A field is erased (-1), stored in a data slot, or recovered
            # from a literal index of a single-constructor proposition.
            if (!$level) { $fields += -1 }
            elseif (!$info.Sort) {
                $index = [array]::IndexOf($result, $binder.Variable)
                if ($index -lt 0) { $info.Singleton = $false }
                $fields += $index
            } elseif (Test-Logical $field $locals) { $fields += -1 }
            else {
                $fields += $slot
                $slot++
            }
            $locals = Add-Local $locals $binder.Variable $field
        }
        $null = Get-Sort $tel.Tail $locals
        Assert-FamilyUse $family $params $tel.Tail
        $ctors += @{
            Kind = 'Ctor'
            Ref = New-Node Const ([Symbol]::new($entry.Name, $family.Data.Levels))
            Parent = $family.Data
            Type = New-Abstraction Pi $info.Parameters $entry.Type
            Tag = $ctors.Length
            Offset = $params.Length
            Fields = $fields
            Recursive = $recursive
            Arity = $locals.Count
        }
    }
    foreach ($ctor in $ctors) { $world.Add($ctor.Ref.Data, $ctor) }
    $info.K = !$info.Sort -and $ctors.Length -eq 1 -and $ctors[0].Arity -eq $params.Length
    $info.Constructors = $ctors
}

# The motive takes the indices, then the value. A branch must produce
# the motive at the indices returned by its own constructor.
function Get-MotiveResult($motive, $offset, $type, $value) {
    $indices = @((Get-Spine $type).Arguments | Select-Object -Skip $offset)
    New-Application $motive ($indices + $value)
}

function Get-BranchType($ctor, $params, $motive, $fold) {
    $tel = Get-Telescope $ctor.Type $params
    $fields = $tel.Binders
    $arguments = @($fields.ForEach('Variable'))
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
    $indices = (Get-Telescope $info.Type $params).Binders
    $variables = @($indices.ForEach('Variable'))
    $major = New-Application $family ($params + $variables)
    @{
        Type = $type
        Arguments = $app.Arguments
        Family = $family
        Info = $info
        Params = $params
        Binders = $indices + @{ Variable = New-Node Var major; Domain = $major }
    }
}
