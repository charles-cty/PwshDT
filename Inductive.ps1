# A mutual block shares parameters. A nested family such as List (Tree A)
# adds another motive, obtained by specializing its checked constructors.
function Complete-Block($block) {
    if (!$block.Length) { throw 'Empty mutual block' }
    $symbols = [Symbol[]]$block.ForEach({ $_.Family.Data })
    foreach ($item in $block) { Read-Constructors $item.Family $item.Constructors $symbols }
    foreach ($item in $block) {
        $info = $world[$item.Family.Data]
        $info.Block = $block
        $info.Group = @(Get-Group $item.Family.Data $symbols)
    }
    foreach ($item in $block) {
        $info = $world[$item.Family.Data]
        $info.Constructors = $info.Pending
        foreach ($ctor in $info.Constructors) { $world.Add($ctor.Ref.Data, $ctor) }
    }
}

function Get-Group($root, $symbols) {
    $info = $world[$root]
    $params = @($info.Parameters.ForEach('Variable'))
    $scope = $info.Scope
    # Insertion order gives each family a stable motive index.
    $queue = [ordered]@{}
    foreach ($symbol in (@($root) + ($symbols -ne $root))) {
        $other = $world[$symbol]
        if (!(Test-Level $info.Sort $other.Sort) -or $other.Parameters.Length -ne $params.Length) {
            throw 'Mutual families must share their parameters and sort'
        }
        $type = $other.Type
        foreach ($param in $info.Parameters) {
            Assert-Equal $param.Domain $type.Kids[0]
            $type = $type.Open($param.Variable)
        }
        $queue.Add($symbol, @{ Family = New-Node Const $symbol; Params = $params; Index = $queue.Count })
    }
    $start = 0
    for ($owner = 0; $owner -lt $queue.Count; $owner++) {
        $case = $queue[$owner]
        $case.Start = $start
        $family = $world[$case.Family.Data]
        $constructors = $family.Constructors ?? $family.Pending
        $case.Branches = @(foreach ($ctor in $constructors) {
            $tel = Get-Telescope $ctor.Type $case.Params
            if ($owner -ge $symbols.Length) { Assert-Indices (Get-Spine $tel.Tail) $ctor.Offset $symbols }
            $branch = $ctor.Clone()
            $branch.Owner = $owner
            # Tags are local to a family. Numbers select arms across the whole group.
            $branch.Number = $start + $ctor.Tag
            $branch.Recursive = @()
            for ($i = 0; $i -lt $tel.Binders.Length; $i++) {
                $field = $tel.Binders[$i].Domain
                if (!$field.Mentions($symbols)) { continue }
                $path = Get-Telescope $field
                foreach ($arg in $path.Binders) {
                    if ($arg.Domain.Mentions($symbols)) { throw 'Expected a strictly positive field' }
                }
                $target = Find-Target $path.Tail $queue $params $symbols $scope
                $branch.Recursive += @{ Index = $i; Target = $target; Function = $path.Binders.Length -gt 0 }
            }
            $branch
        })
        $start += $case.Branches.Length
        $case
    }
}

function Find-Target($type, $queue, $params, $symbols, $scope) {
    $app = Get-Spine $type
    $head = $app.Head
    if ($head.Kind -ne 'Const' -or $world[$head.Data].Kind -ne 'Family') {
        throw 'Expected a strictly positive inductive field'
    }
    $target = $world[$head.Data]
    if ($null -eq $target.Constructors) {
        Assert-FamilyUse $head $params $type $symbols
        if (!$queue.Contains($head.Data)) { throw 'Unexpected pending family' }
        return $queue[$head.Data].Index
    }
    # The container parameters may use the block parameters. Indices
    # may vary with earlier fields but cannot contain recursive types.
    if (!$target.Sort -or !$world[$symbols[0]].Sort) { throw 'Expected nested data' }
    $fixed = @($app.Arguments | Select-Object -First $target.Parameters.Length)
    Assert-Indices $app $fixed.Length $symbols
    $prefix = New-Application $head $fixed
    $null = Get-TermType $prefix $scope
    if ($queue.Contains($head.Data)) {
        Assert-Equal (New-Application $head $queue[$head.Data].Params) $prefix
    } else {
        $queue.Add($head.Data, @{ Family = $head; Params = $fixed; Index = $queue.Count })
    }
    $queue[$head.Data].Index
}

# Core layout is major, motives, branches. A recursive call changes
# the focus but keeps the same motives and branch order.
function Get-Plan($plan, $rule, $first = $null) {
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
    $plan.Branches = @(foreach ($item in $group) { $item.Branches })
    $plan.Cases = @(foreach ($item in $group) {
        $argsAt = @(foreach ($arg in $item.Params) { $arg.Copy($map, $false) })
        $case = if ($item.Index -eq $rule.Focus) {
            Assert-Equal (New-Application $item.Family $argsAt) (New-Application $plan.Family $plan.Params)
            $plan.Clone()
        } else { Get-Case $item.Family $argsAt }
        $case.Start = $item.Start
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
