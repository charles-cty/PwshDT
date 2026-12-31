# A mutual block shares parameters. A nested family such as List (Tree A)
# adds another motive, obtained by specializing its checked constructors.
function Test-Occurrence($type, $block) {
    foreach ($item in $block) {
        if ($type.Mentions($item.Family.Data)) { return $true }
    }
    $false
}

function Complete-Family($family, $constructors) {
    Complete-Block @(@{ Family = $family; Constructors = $constructors })
}

function Complete-Block($block) {
    if (!$block.Length) { throw 'Empty mutual block' }
    foreach ($item in $block) { Read-Constructors $item.Family $item.Constructors $block }
    foreach ($item in $block) {
        $info = $world[$item.Family.Data]
        $info.Block = $block
        $info.Group = @(Get-Group $item $block)
    }
    foreach ($item in $block) {
        $info = $world[$item.Family.Data]
        $info.Constructors = $info.Pending
        foreach ($ctor in $info.Constructors) { $world.Add($ctor.Ref.Data, $ctor) }
    }
}

function Get-Group($root, $block) {
    $info = $world[$root.Family.Data]
    $params = @($info.Parameters.ForEach('Variable'))
    $scope = $info.Scope
    $queue = [Collections.Generic.List[object]]::new()
    foreach ($item in (@($root) + @($block | Where-Object { $_ -ne $root }))) {
        $other = $world[$item.Family.Data]
        if (!(Test-Level $info.Sort $other.Sort) -or $other.Parameters.Length -ne $params.Length) {
            throw 'Mutual families must share their parameters and sort'
        }
        $type = $other.Type
        foreach ($param in $info.Parameters) {
            Assert-Equal $param.Domain $type.Kids[0]
            $type = $type.Open($param.Variable)
        }
        $queue.Add(@{ Family = $item.Family; Params = $params; Constructors = $other.Pending })
    }
    for ($owner = 0; $owner -lt $queue.Count; $owner++) {
        $case = $queue[$owner]
        $case.Branches = @(foreach ($ctor in $case.Constructors) {
            $tel = Get-Telescope $ctor.Type $case.Params
            $branch = $ctor.Clone()
            $branch.Owner = $owner
            $branch.Recursive = @()
            for ($i = 0; $i -lt $tel.Binders.Length; $i++) {
                $field = $tel.Binders[$i].Domain
                if (!(Test-Occurrence $field $block)) { continue }
                $path = Get-Telescope $field
                foreach ($arg in $path.Binders) {
                    if (Test-Occurrence $arg.Domain $block) { throw 'Expected a strictly positive field' }
                }
                $target = Find-Target $path.Tail $queue $params $block $scope
                $branch.Recursive += @{ Index = $i; Target = $target; Function = $path.Binders.Length -gt 0 }
            }
            $branch
        })
        $case
    }
}

function Find-Target($type, $queue, $params, $block, $scope) {
    $app = Get-Spine $type
    $head = $app.Head
    if ($head.Kind -ne 'Const' -or $world[$head.Data].Kind -ne 'Family') {
        throw 'Expected a strictly positive inductive field'
    }
    $target = $world[$head.Data]
    # Nested parameters must be fixed across the block. Checking them
    # in the parameter context rules out dependencies on local fields.
    if ($null -ne $target.Constructors) {
        if (!$target.Sort -or $target.Arity -ne $target.Parameters.Length) {
            throw 'Expected a non-indexed data container'
        }
        $null = Get-Sort $type $scope
        if (!$world[$block[0].Family.Data].Sort) {
            throw 'Nested data in a recursive proposition'
        }
    }
    for ($i = 0; $i -lt $queue.Count; $i++) {
        $case = $queue[$i]
        if ($case.Family.Data -ne $head.Data) { continue }
        if ($null -eq $target.Constructors) { Assert-FamilyUse $head $params $type $block }
        else { Assert-Equal (New-Application $head $case.Params) $type }
        return $i
    }
    if ($null -eq $target.Constructors) { throw 'Unexpected pending family' }
    $queue.Add(@{ Family = $head; Params = $app.Arguments; Constructors = $target.Constructors })
    $queue.Count - 1
}

# Core layout is major, motives, branches. A recursive call changes
# the focus but keeps the same motives and branch order.
function Get-Plan($type, $rule, $first = $null) {
    $plan = Get-Elimination $type
    $root = $world[$rule.Family]
    $group = $root.Group
    if (!$rule.Induct) { $group = @($group[0]) }
    if ($rule.Focus -lt 0 -or $rule.Focus -ge $group.Length -or
        $group[$rule.Focus].Family.Data -ne $plan.Family.Data) { throw 'Invalid eliminator' }
    $params = $plan.Params
    if ($rule.Focus) {
        # A quoted neutral call on a nested family retains the root
        # parameters in the domain of the first motive's major binder.
        $domain = $first
        for ($i = $root.Parameters.Length; $i -lt $root.Arity; $i++) { $domain = $domain.Kids[1] }
        $params = @((Get-Spine $domain.Kids[0]).Arguments | Select-Object -First $root.Parameters.Length)
    }
    $map = @{}
    for ($i = 0; $i -lt $root.Parameters.Length; $i++) { $map[$root.Parameters[$i].Variable] = $params[$i] }
    $plan.Branches = @()
    $plan.Cases = @(for ($i = 0; $i -lt $group.Length; $i++) {
        $item = $group[$i]
        $argsAt = @(foreach ($arg in $item.Params) { $arg.Copy($map, $false) })
        $case = if ($i -eq $rule.Focus) {
            Assert-Equal (New-Application $item.Family $argsAt) (New-Application $plan.Family $plan.Params)
            $plan.Clone()
        } else {
            $indices = (Get-Telescope $world[$item.Family.Data].Type $argsAt).Binders
            Get-Elimination (New-Application $item.Family ($argsAt + @($indices.ForEach('Variable'))))
        }
        $case.Index = $i
        $case.Start = $plan.Branches.Length
        foreach ($ctor in $item.Branches) {
            $branch = $ctor.Clone()
            $branch.Position = 1 + $group.Length + $plan.Branches.Length
            $plan.Branches += $branch
        }
        $case
    })
    $plan
}

function Get-MotiveLevel($motive, $case, $scope) {
    $type = Get-TermType $motive $scope
    foreach ($binder in $case.Binders) {
        if ($type.Kind -ne 'Pi') { throw 'Invalid motive' }
        Assert-Equal $type.Kids[0] $binder.Domain
        $scope = Add-Local $scope $binder.Variable $binder.Domain
        $type = $type.Open($binder.Variable)
    }
    Get-SortLevel $type
}
