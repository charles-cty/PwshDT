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
    if ($root.Kind -eq 'Const' -and $world[$root.Data].Kind -eq 'Family') { return $world[$root.Data].Sort -eq 0 }
    (Get-Sort $head $scope) -eq 0
}

# During admission, all local scopes share the declaration's set of symbolic
# levels. Collect them while typing, including domains and erased proofs.
# The optional erasure table never authorizes a check.
function Get-TermType($term, $scope, $erase = $null) {
    $parts = $term.Kids
    $actual = switch ($term.Kind) {
        Var {
            if (!$scope[$term]) { throw "Unbound variable $term" }
            $scope[$term]
        }
        Const {
            if (!$world[$term.Data]) { throw "Unknown constant $term" }
            foreach ($u in $term.Data.Levels) {
                if ($u -is [Level] -and $scope['Levels']) { $scope.Levels[$u] = $true }
            }
            $world[$term.Data].Type
        }
        Sort {
            if ($term.Data -is [Level]) {
                if ($scope['Levels']) { $scope.Levels[$term.Data] = $true }
            } elseif ($term.Data -lt 0) { throw 'Invalid sort' }
            New-Node Sort (New-Level succ $term.Data)
        }
        { $_ -in 'Lam','Pi' } {
            $domain = Get-Sort $parts[0] $scope
            if ($null -ne $erase -and (Test-Logical $parts[0] $scope)) { $erase[$term.Data] = $true }
            $locals = Add-Local $scope $term.Data $parts[0]
            $body = Get-TermType $parts[1] $locals $erase
            if ($term.Kind -eq 'Lam') { New-Node Pi $term.Data @($parts[0], $body) }
            else { Get-ProductSort $domain (Get-SortLevel $body) }
        }
        App {
            $fn = Get-Head (Get-TermType $parts[0] $scope $erase)
            if ($fn.Kind -ne 'Pi') { throw [ProofFailure]::new("Cannot apply $($parts[0]) of type $fn") }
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
            foreach ($u in $term.Data.Family.Levels) {
                if ($u -is [Level] -and $scope['Levels']) { $scope.Levels[$u] = $true }
            }
            $type = Get-TermType $parts[0] $scope $erase
            $plan = Get-Plan (Get-Elimination $type) $term.Data $parts[1]
            $count = $plan.Cases.Length
            if ($parts.Length -ne 1 + $count + $plan.Branches.Length) { throw 'Invalid eliminator' }
            $motives = $parts[1..$count]
            for ($i = 0; $i -lt $count; $i++) {
                $case = $plan.Cases[$i]
                $level = Get-MotiveLevel $motives[$i] $case $scope
                if ($level -and !$case.Info.Sort -and $case.Info.Constructors.Length -and
                    (!$case.Info.Singleton -or $count -gt 1)) {
                    throw [ProofFailure]::new('Cannot eliminate this proposition into data')
                }
                if ($i -and $computes -ne [bool]$level) { throw 'Incompatible computational motives' }
                $computes = [bool]$level
            }
            $plan.Arms = @($parts | Select-Object -Skip (1 + $count))
            foreach ($ctor in $plan.Branches) {
                $goal = Get-BranchType $ctor $plan $motives $term.Data.Induct
                Assert-Equal (Get-TermType $plan.Arms[$ctor.Number] $scope $erase) $goal
            }
            if ($null -ne $erase -and $computes) {
                $erase[$term] = Get-BranchCode $plan $term $scope $erase
            }
            Get-MotiveResult $motives[$term.Data.Focus] $plan.Params.Length $plan.Type $parts[0]
        }
        default { throw "Invalid Core node $($term.Kind)" }
    }
    if ($null -ne $erase -and (Test-Logical $actual $scope)) { $erase[$term] = $true }
    $actual
}

# A specialization may bind a compound level such as max u v.
function Assert-ClosedLevels($symbol, $used) {
    $bound = @(foreach ($level in $symbol.Levels) { Get-Parameters $level })
    foreach ($level in $used.Keys) {
        foreach ($param in (Get-Parameters $level)) {
            if ($param -notin $bound) { throw "Free universe $param in $symbol" }
        }
    }
}

# Only the kernel extends the environment. A source definition and each
# universe specialization pass through the same admission rule.
function Add-Postulate($symbol, $signature, $kind, $standard) {
    $scope = @{ Levels = @{} }
    $null = Get-Sort $signature $scope
    Assert-ClosedLevels $symbol $scope.Levels
    $world.Add($symbol, @{
        Kind = $kind
        Type = $signature
        Standard = $standard
        Noncomputable = $kind -eq 'Axiom'
    })
    New-Node Const $symbol
}

function Add-Definition($symbol, $body, $signature = $null, $kind = 'Def', $marked = $false) {
    $scope = @{ Levels = @{} }
    if ($signature) { $null = Get-Sort $signature $scope }
    $erase = @{}
    $actual = Get-TermType $body $scope $erase
    if ($signature) { Assert-Equal $actual $signature }
    Assert-ClosedLevels $symbol $scope.Levels
    if (!$marked) { Assert-Computable $body $erase }
    $world.Add($symbol, @{
        Kind = $kind
        Noncomputable = $marked
        Type = $signature ?? $actual
        Body = $body
        Erase = $erase
    })
    New-Node Const $symbol
}

# A pending family may occur in its fields but cannot be eliminated.
function New-Family($name, $signature, $offset) {
    # The block's levels are known only after reading the constructor types.
    $used = @{}
    $null = Get-Sort $signature @{ Levels = $used }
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
        PendingLevels = $used
        Arity = $tel.Binders.Length
        Sort = $tel.Tail.Data
        Constructors = $null
    })
    $family
}

function Assert-FamilyUse($family, $params, $type, $symbols) {
    $app = Get-Spine $type
    if ($app.Head.Kind -ne 'Const' -or $app.Head.Data -ne $family.Data -or
        $app.Arguments.Length -ne $world[$family.Data].Arity) {
        throw "Expected a fully applied $family in a strictly positive position"
    }
    for ($i = 0; $i -lt $params.Length; $i++) {
        if ($app.Arguments[$i] -ne $params[$i]) { throw "Nonuniform parameter of $family" }
    }
    Assert-Indices $app $params.Length $symbols
}

function Assert-Indices($app, $offset, $symbols) {
    foreach ($argument in ($app.Arguments | Select-Object -Skip $offset)) {
        if ($argument.Mentions($symbols)) { throw "Recursive occurrence in an index of $($app.Head)" }
    }
}

# Check each field once in the context of the family parameters and
# preceding fields. Do not expose any constructor until the whole block passes.
function Read-Constructors($family, $constructors, $symbols) {
    $info = $world[$family.Data]
    if ($null -ne $info.Constructors) { throw "Already defined $family" }
    $params = @($info.Parameters.ForEach('Variable'))
    $scope = $info.Scope + @{ Levels = $info.PendingLevels }
    $ctors = @()
    $info.Singleton = !$info.Sort -and $constructors.Length -eq 1
    foreach ($entry in $constructors) {
        $tel = Get-Telescope $entry.Type
        $locals = $scope
        $fields = @()
        $slot = 0
        $result = (Get-Spine $tel.Tail).Arguments
        foreach ($binder in $tel.Binders) {
            $field = $binder.Domain
            $level = Get-Sort $field $locals
            if ($info.Sort -and !(Test-Bound $level $info.Sort)) {
                throw "Constructor field $field exceeds the universe of $family"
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
        Assert-FamilyUse $family $params $tel.Tail $symbols
        $symbol = [Symbol]::new($entry.Name, $family.Data.Levels)
        if ($family.Data.Origin -ne $family.Data) {
            $symbol.Origin = $world[$family.Data.Origin].Constructors[$ctors.Length].Ref.Data
        }
        $ctors += @{
            Kind = 'Ctor'
            Ref = New-Node Const $symbol
            Parent = $family.Data
            Type = New-Abstraction Pi $info.Parameters $entry.Type
            Tag = $ctors.Length
            Offset = $params.Length
            Fields = $fields
            Binders = $info.Parameters + $tel.Binders
        }
    }
    Assert-ClosedLevels $family.Data $scope.Levels
    $info.Remove('PendingLevels')
    $info.K = !$info.Sort -and $ctors.Length -eq 1 -and !$ctors[0].Fields.Length
    $info.Pending = $ctors
}

# The motive takes the indices, then the value. A branch must produce
# the motive at the indices returned by its own constructor.
function Get-MotiveResult($motive, $offset, $type, $value) {
    $indices = @((Get-Spine $type).Arguments | Select-Object -Skip $offset)
    New-Application $motive ($indices + $value)
}

function Get-BranchType($ctor, $plan, $motives, $fold) {
    $params = $plan.Cases[$ctor.Owner].Params
    $motive = $motives[$ctor.Owner]
    $tel = Get-Telescope $ctor.Type $params
    $fields = $tel.Binders
    $arguments = @($fields.ForEach('Variable'))
    $value = New-Application $ctor.Ref ($params + $arguments)
    $result = Get-MotiveResult $motive $params.Length $tel.Tail $value
    if ($fold) {
        foreach ($rec in $ctor.Recursive) {
            $field = $fields[$rec.Index]
            $path = Get-Telescope $field.Domain
            $child = New-Application $field.Variable @($path.Binders.ForEach('Variable'))
            $target = $plan.Cases[$rec.Target]
            $resultType = Get-MotiveResult $motives[$rec.Target] $target.Params.Length $path.Tail $child
            $ih = New-Abstraction Pi $path.Binders $resultType
            $fields += @{ Variable = New-Node Var ih; Domain = $ih }
        }
    }
    New-Abstraction Pi $fields $result
}

function Get-Elimination($type) {
    $type = Get-Head $type
    $app = Get-Spine $type
    $family = $app.Head
    if ($family.Kind -ne 'Const') { throw [ProofFailure]::new("Cannot eliminate $type") }
    $info = $world[$family.Data]
    if ($info.Kind -ne 'Family' -or $null -eq $info.Constructors -or $info.Arity -ne $app.Arguments.Length) {
        throw [ProofFailure]::new("Cannot eliminate $type")
    }
    $params = @($app.Arguments | Select-Object -First $info.Parameters.Length)
    $plan = Get-Case $family $params
    $plan.Type = $type
    $plan.Arguments = $app.Arguments
    $plan
}

function Get-Case($family, $params) {
    $info = $world[$family.Data]
    $indices = (Get-Telescope $info.Type $params).Binders
    $variables = @($indices.ForEach('Variable'))
    $major = New-Application $family ($params + $variables)
    @{
        Family = $family
        Info = $info
        Params = $params
        Binders = $indices + @{ Variable = New-Node Var major; Domain = $major }
    }
}

# A singleton proof has no runtime representation. Its indices supply
# the data arguments of the sole branch, including recursive calls on Acc.
function Get-RuntimeMajor($case, $value, $type, $scope, $erase) {
    $info = $case.Info
    if ($case.Start) { return New-Node Shift $case.Start $value }
    if ($info.Sort -or !$info.Constructors.Length) { return $value }
    $argsAt = (Get-Spine $type).Arguments
    $ctor = $info.Constructors[0]
    $fields = @(for ($i = 0; $i -lt $argsAt.Length; $i++) {
        if ($i -in $ctor.Fields) {
            $null = Get-TermType $argsAt[$i] $scope $erase
            $argsAt[$i]
        } else { New-Node Null $null }
    })
    New-Node Pack $ctor $fields
}

# Derive runtime calls from the same telescope as the induction hypotheses.
# The emitter only needs ordinary closures and a reference to the fold.
function Get-BranchCode($plan, $term, $scope, $erase) {
    $self = New-Node Var recur
    $major = Get-RuntimeMajor $plan.Cases[$term.Data.Focus] $term.Kids[0] $plan.Type $scope $erase
    $branches = @(foreach ($ctor in $plan.Branches) {
        $tel = Get-Telescope $ctor.Type $plan.Cases[$ctor.Owner].Params
        $slots = @{}
        $locals = $scope.Clone()
        $argsAt = @($tel.Binders.ForEach('Variable'))
        for ($i = 0; $i -lt $argsAt.Length; $i++) {
            $slots[$argsAt[$i]] = $ctor.Fields[$i]
            $locals[$argsAt[$i]] = $tel.Binders[$i].Domain
        }
        if ($term.Data.Induct) {
            foreach ($rec in $ctor.Recursive) {
                $path = Get-Telescope $tel.Binders[$rec.Index].Domain
                $inner = $locals.Clone()
                foreach ($b in $path.Binders) {
                    $inner[$b.Variable] = $b.Domain
                    if (Test-Logical $b.Domain $inner) { $erase[$b.Variable] = $true }
                }
                $child = New-Application $argsAt[$rec.Index] @($path.Binders.ForEach('Variable'))
                $arg = Get-RuntimeMajor $plan.Cases[$rec.Target] $child $path.Tail $inner $erase
                $argsAt += New-Abstraction Lam $path.Binders (New-Application $self $arg)
            }
        }
        @{ Tag = $ctor.Number; Slots = $slots; Arm = $plan.Arms[$ctor.Number]; Arguments = $argsAt }
    })
    # A fully applied fold can pass the motive's function arguments
    # directly. Only erase domains fixed by the motive for every child.
    $erased = @()
    if ($plan.Cases.Length -eq 1) {
        $motive = $term.Kids[1]
        while ($motive.Kind -eq 'Lam') {
            $scope = Add-Local $scope $motive.Data $motive.Kids[0]
            $motive = $motive.Kids[1]
        }
        $i = 0
        while ($motive.Kind -eq 'Pi') {
            if (Test-Logical $motive.Kids[0] $scope) { $erased += $i }
            $scope = Add-Local $scope $motive.Data $motive.Kids[0]
            $motive = $motive.Kids[1]
            $i++
        }
    }
    @{ Major = $major; Self = $self; Branches = $branches; Erased = $erased }
}

# Follow exactly the live operands of the emitted program. In particular,
# an equality proof is erased, but an index recovered by a match can be live.
function Assert-Computable($term, $erase) {
    $layout = $erase[$term]
    if ($layout -is [bool]) { return }
    if ($term.Kind -eq 'Const' -and $world[$term.Data]['Noncomputable']) {
        throw "Execution depends on $term. Mark the definition noncomputable."
    }
    if ($term.Kind -eq 'Lam') { return Assert-Computable $term.Kids[1] $erase }
    if ($layout) {
        Assert-Computable $layout.Major $erase
        foreach ($branch in $layout.Branches) {
            Assert-Computable $branch.Arm $erase
            foreach ($arg in $branch.Arguments) { Assert-Computable $arg $erase }
        }
    } else {
        foreach ($kid in $term.Kids) { Assert-Computable $kid $erase }
    }
}
