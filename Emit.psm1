using namespace System.Reflection
using namespace System.Reflection.Emit
using namespace System.Reflection.Metadata
using namespace System.Reflection.Metadata.Ecma335
using namespace System.Reflection.PortableExecutable
using module ./Core.psm1
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

. "$PSScriptRoot/Runtime.ps1"

# Count uses along one execution path. Mutually exclusive arms can
# each keep a single tail call without forcing the child on entry.
function Get-Uses($term, $var, $erase) {
    if ($erase[$term] -is [bool]) { return 0 }
    if ($term -eq $var) { return 1 }
    if ($term.Kind -eq 'Lam') { return Get-Uses $term.Kids[1] $var $erase }
    if ($term.Kind -eq 'Elim') {
        $layout = $erase[$term]
        $most = 0
        foreach ($branch in $layout.Branches) {
            $uses = Get-Uses $branch.Arm $var $erase
            foreach ($arg in $branch.Arguments) { $uses += Get-Uses $arg $var $erase }
            $most = [Math]::Max($most, $uses)
        }
        return $most + (Get-Uses $layout.Major $var $erase)
    }
    $count = 0
    foreach ($kid in $term.Kids) { $count += Get-Uses $kid $var $erase }
    $count
}

# Immediate lambda applications become lets. Branch fields and induction
# hypotheses are aliases instead, to keep a final call in tail position.
function Set-Arguments($body, $operands, $erase, $aliases = $null) {
    $bindings = @()
    foreach ($arg in $operands) {
        if ($body.Kind -ne 'Lam') {
            $body = New-Application $body $arg
            continue
        }
        $var = $body.Data
        $body = $body.Kids[1]
        if ($erase[$var]) { continue }
        if ($null -ne $aliases) { $aliases[$var] = $arg }
        else {
            if ($erase[$arg] -is [bool]) { $arg = New-Node Null $null }
            $bindings += @{ Variable = $var; Domain = $arg }
        }
    }
    New-Abstraction Let $bindings $body
}

# Saturated calls use static methods. Escaping functions keep the
# curried delegate interface, with the environment bound to slot zero.
class Emitter {
    [TypeBuilder] $Program
    [hashtable] $Globals = @{}
    [hashtable] $Workers = @{}
    [int] $Serial
    [type] $Closure = [Func[object,object]]
    [type] $Binary = [Func[object,object,object]]
    [MethodBuilder] $Curry
    [MethodBuilder] $InvokePair

    [hashtable] $World
    [ILGenerator] $Init
    [MethodBuilder] $Initialize

    [type] $Value
    [ConstructorInfo] $Pack

    Emitter($world, $assembly) {
        $this.World = $world
        $module = $assembly.DefineDynamicModule('Code')
        $node = Get-ValueType ($assembly -is [PersistedAssemblyBuilder] ? $module : $null)
        $this.Pack = $node.GetConstructors()[0]
        $this.Value = $node
        $this.Program = $module.DefineType('Program', 'Public')
        $this.Initialize = $this.Program.DefineMethod('Initialize', 'Public,Static', [void], [type[]]@())
        $this.Init = $this.Initialize.GetILGenerator()
    }

    [void] Load([ILGenerator] $il, [string] $name) {
        $il.Emit([OpCodes]::Ldfld, $this.Value.GetField($name))
    }

    # Static workers take their live arguments together. A nested method
    # also receives an environment in slot zero. Negative locations encode
    # method arguments, nonnegative ones index the captured values.
    [MethodBuilder] Compile([Term] $term, $erase, $caller, [Term[]] $vars) {
        $fold = $caller -and $term.Kind -eq 'Elim' -and $vars[0] -eq $erase[$term].Self
        $live = $vars.Where({ $_.Kind -eq 'Var' })
        $types = @([object]) * $live.Count
        if ($caller) { $types = @([object[]]) + $types }
        $this.Serial++
        $method = $this.Program.DefineMethod("term$($this.Serial)", 'Public,Static', [object], [type[]]$types)
        $frame = @{
            IL = $method.GetILGenerator()
            Erase = $erase
            Locals = @{}
            Free = [Collections.Generic.List[Term]]::new()
            Inline = if ($caller) { $caller.Inline.Clone() } else { @{} }
        }
        $slot = $caller ? -2 : -1
        foreach ($var in $live) { $frame.Locals[$var] = $slot-- }
        if ($fold) {
            # Only a fold needs a recursive entry and its own environment.
            $env = New-Node Var env
            $frame.Locals[$env] = -1
            $frame.Inline[$vars[0]] = New-Node Direct @{
                Method = $method; Env = $env; Arity = $vars.Length
                Keep = (0..($vars.Length - 1)).Where({ $vars[$_].Kind -eq 'Var' })
            }
            $frame.IL.Emit([OpCodes]::Ldarg_1)
            $this.Branches($frame, $erase[$term], $vars, $true)
        } else { $this.Emit($frame, $term, $true) }
        $frame.IL.Emit([OpCodes]::Ret)
        if ($frame.Free.Count) {
            if (!$caller) { throw 'Free variable in closed term' }
            $this.Vector($caller, $frame.Free)
        }
        if ($caller) { $caller.Captured = $frame.Free.Count }
        return $method
    }

    [FieldBuilder] Store([string] $name) {
        $field = $this.Program.DefineField($name, [object], 'Private,Static')
        $this.Init.Emit([OpCodes]::Stsfld, $field)
        return $field
    }

    # A direct call uses the definition's mask. An argument that happens
    # to be a proof at one instantiation can still occupy a generic slot.
    [void] Define([Symbol] $sym) {
        if ($this.Globals[$sym] -or $this.Workers[$sym]) { return }
        $decl = $this.World[$sym]
        $erase = @{}
        if ($decl.Kind -eq 'Ctor') {
            $binders = $decl.Binders
            $fields = @(for ($i = 0; $i -lt $decl.Fields.Length; $i++) {
                if ($decl.Fields[$i] -ge 0) { $binders[$decl.Offset + $i].Variable }
            })
            $body = New-Node Pack $decl $fields
            $live = $fields
        } elseif ($decl.Kind -in 'Quot.mk','Quot.lift') {
            $binders = (Get-Telescope $decl.Type).Binders
            $body = $binders[-1].Variable
            $live = @($body)
            if ($decl.Kind -eq 'Quot.lift') {
                $live = @($binders[3].Variable, $body)
                $body = New-Application $binders[3].Variable $body
            }
        } else {
            $erase = $decl.Erase
            $body = $decl.Body
            $binders = @(while ($body.Kind -eq 'Lam') {
                @{ Variable = $body.Data; Domain = $body.Kids[0] }
                $body = $body.Kids[1]
            })
            $live = @($binders.ForEach('Variable').Where({ !$erase[$_] -and (Get-Uses $body $_ $erase) }))
        }
        $params = @($binders.ForEach('Variable'))
        $keep = @(foreach ($var in $live) { [array]::IndexOf($params, $var) })
        $worker = @{ Arity = $binders.Length; Keep = $keep; Params = $params; Binders = $binders }
        $method = $this.Compile($body, $erase, $null, $live)
        if (!$binders.Length) {
            $this.Init.Emit([OpCodes]::Call, $method)
            $this.Globals[$sym] = $this.Store($method.Name)
            return
        }
        $worker.Method = $method
        $this.Workers[$sym] = $worker
        if ($decl.Kind -eq 'Ctor' -and !$live.Length) {
            $this.Init.Emit([OpCodes]::Call, $method)
            $worker.Value = $this.Store($method.Name)
        }
    }

    # Build a curried wrapper only if a function escapes or is exported.
    [FieldBuilder] Global([Symbol] $sym) {
        $this.Define($sym)
        if ($this.Globals[$sym]) { return $this.Globals[$sym] }
        $worker = $this.Workers[$sym]
        $call = New-Application (New-Node Direct $worker) $worker.Params
        $mask = @{}
        for ($i = 0; $i -lt $worker.Arity; $i++) {
            if ($i -notin $worker.Keep) { $mask[$worker.Params[$i]] = $true }
        }
        $method = $this.Compile((New-Abstraction Lam $worker.Binders $call), $mask, $null, @())
        $this.Init.Emit([OpCodes]::Call, $method)
        $this.Globals[$sym] = $this.Store($method.Name)
        return $this.Globals[$sym]
    }

    [void] Vector($frame, $elements) {
        $il = $frame.IL
        $il.Emit([OpCodes]::Ldc_I4, [int]$elements.Count)
        $il.Emit([OpCodes]::Newarr, [object])
        for ($i = 0; $i -lt $elements.Count; $i++) {
            $il.Emit([OpCodes]::Dup)
            $il.Emit([OpCodes]::Ldc_I4, $i)
            $this.Emit($frame, $elements[$i])
            $il.Emit([OpCodes]::Stelem_Ref)
        }
    }

    # Keep unary delegates at higher-order boundaries. A binary closure
    # is the target of its curried adapter, so f x y can skip the partial
    # application. Both entry points are emitted once per program.
    [void] BinaryAdapters() {
        if ($this.Curry) { return }
        $f = New-Node Var f
        $x = New-Node Var x
        $y = New-Node Var y
        $call = New-Node Binary $null @($f, $x, $y)
        $partial = New-Node Lam $y @((New-Node Null $null), $call)
        $this.Curry = $this.Compile($partial, @{}, $null, @($f, $x))

        $this.InvokePair = $this.Program.DefineMethod('InvokePair', 'Private,Static', [object],
            [type[]]@([object], [object], [object]))
        $il = $this.InvokePair.GetILGenerator()
        $fast = $il.DefineLabel()
        $il.Emit([OpCodes]::Ldarg_0)
        $il.Emit([OpCodes]::Castclass, $this.Closure)
        $il.Emit([OpCodes]::Callvirt, [Delegate].GetProperty('Target').GetMethod)
        $il.Emit([OpCodes]::Isinst, $this.Binary)
        $il.Emit([OpCodes]::Dup)
        $il.Emit([OpCodes]::Brtrue, $fast)
        $il.Emit([OpCodes]::Pop)
        $il.Emit([OpCodes]::Ldarg_0)
        $il.Emit([OpCodes]::Castclass, $this.Closure)
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
        $il.Emit([OpCodes]::Castclass, $this.Closure)
        $il.Emit([OpCodes]::Ldarg_2)
        $il.Emit([OpCodes]::Tailcall)
        $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
        $il.Emit([OpCodes]::Ret)
        $il.MarkLabel($fast)
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Ldarg_2)
        $il.Emit([OpCodes]::Tailcall)
        $il.Emit([OpCodes]::Callvirt, $this.Binary.GetMethod('Invoke'))
        $il.Emit([OpCodes]::Ret)
    }

    # Flatten the application before emitting any arguments. A branch
    # alias can expose a recursive call beneath one more application.
    [void] Apply($frame, $head, [Term[]] $operands, [bool] $tail) {
        $il = $frame.IL
        while ($head.Kind -eq 'App' -or $frame.Inline[$head]) {
            $call = Get-Spine ($frame.Inline[$head] ?? $head)
            $operands = $call.Arguments + $operands
            $head = $call.Head
        }
        if ($head.Kind -eq 'Lam') {
            $body = Set-Arguments $head $operands $frame.Erase
            $this.Emit($frame, $body, $tail)
            return
        }
        $n = $operands.Length
        $worker = $null
        $start = 0
        if ($head.Kind -eq 'Const') {
            $this.Define($head.Data)
            $worker = $this.Workers[$head.Data]
        } elseif ($head.Kind -eq 'Direct') { $worker = $head.Data }
        if ($head.Kind -eq 'Elim') {
            $layout = $frame.Erase[$head]
            # An empty elimination has no tag to inspect, even when the proof was erased.
            if (!$layout.Branches.Length) {
                $il.Emit([OpCodes]::Ldstr, "Unreachable empty elimination of $($head.Data.Family).")
                $il.Emit([OpCodes]::Newobj, [InvalidOperationException].GetConstructor([type[]]@([string])))
                $il.Emit([OpCodes]::Throw)
                return
            }
            # Mutual motives can have different result arities.
            $start = $head.Data.Induct -and $this.World[$head.Data.Family].Group.Length -gt 1 ? 0 : $n
            $vars = @($layout.Self)
            for ($i = 0; $i -lt $start; $i++) {
                $vars += $i -in $layout.Erased ? (New-Node Null $null) : (New-Node Var acc)
            }
            $method = $null
            if ($head.Data.Induct) {
                $method = $this.Compile($head, $frame.Erase, $frame, $vars)
                if (!$frame.Captured) { $il.Emit([OpCodes]::Ldnull) }
            }
            $this.Emit($frame, $layout.Major)
            # A match can return a function. Bind its arguments once before
            # switching. A fold passes the same arguments to its method.
            for ($i = 0; $i -lt $start; $i++) {
                if ($i -in $layout.Erased) { continue }
                $this.Emit($frame, $operands[$i])
                if (!$method) {
                    $local = $frame.Locals[$vars[$i + 1]] = $il.DeclareLocal([object])
                    $il.Emit([OpCodes]::Stloc, $local)
                }
            }
            if (!$method) {
                $this.Branches($frame, $layout, $vars, $tail)
                return
            }
            if ($tail -and $start -eq $n) { $il.Emit([OpCodes]::Tailcall) }
            $il.Emit([OpCodes]::Call, $method)
        } elseif ($worker -and $n -ge $worker.Arity) {
            $start = $worker.Arity
            if ($worker['Value']) { $il.Emit([OpCodes]::Ldsfld, $worker.Value) }
            else {
                if ($worker['Env']) {
                    $this.Emit($frame, $worker.Env)
                    $il.Emit([OpCodes]::Castclass, [object[]])
                }
                foreach ($i in $worker.Keep) { $this.Emit($frame, $operands[$i]) }
                if ($tail -and $n -eq $start) { $il.Emit([OpCodes]::Tailcall) }
                $il.Emit([OpCodes]::Call, $worker.Method)
            }
        } elseif ($head.Kind -eq 'Direct') {
            # A fold returning a function can also pass ih as a value.
            $missing = @(for ($i = $n; $i -lt $worker.Arity; $i++) {
                @{ Variable = New-Node Var arg; Domain = New-Node Null $null }
            })
            $call = New-Application $head ($operands + $missing.ForEach('Variable'))
            $this.Emit($frame, (New-Abstraction Lam $missing $call), $tail)
            return
        } else { $this.Emit($frame, $head) }
        while ($start + 1 -lt $n) {
            $this.BinaryAdapters()
            $this.Emit($frame, $operands[$start])
            $this.Emit($frame, $operands[$start + 1])
            $start += 2
            if ($tail -and $start -eq $n) { $il.Emit([OpCodes]::Tailcall) }
            $il.Emit([OpCodes]::Call, $this.InvokePair)
        }
        if ($start -lt $n) {
            $il.Emit([OpCodes]::Castclass, $this.Closure)
            $this.Emit($frame, $operands[$start])
            if ($tail) { $il.Emit([OpCodes]::Tailcall) }
            $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
        }
    }

    [void] Emit($frame, [Term] $term) {
        $this.Emit($frame, $term, $false)
    }

    # Tail positions end immediately in ret, with no pending operands.
    [void] Emit($frame, [Term] $term, [bool] $tail) {
        $il = $frame.IL
        $layout = $frame.Erase[$term]
        if ($layout -is [bool]) {
            $il.Emit([OpCodes]::Ldnull)
            return
        }
        $parts = $term.Kids
        switch ($term.Kind) {
            Var {
                if ($frame.Inline[$term]) {
                    $this.Emit($frame, $frame.Inline[$term], $tail)
                    return
                }
                $i = $frame.Locals[$term]
                if ($null -eq $i) {
                    $i = $frame.Locals[$term] = $frame.Free.Count
                    $frame.Free.Add($term)
                }
                if ($i -is [LocalBuilder]) { $il.Emit([OpCodes]::Ldloc, $i) }
                elseif ($i -lt 0) { $il.Emit([OpCodes]::Ldarg, [short](-1 - $i)) }
                else {
                    $il.Emit([OpCodes]::Ldarg_0)
                    $il.Emit([OpCodes]::Ldc_I4, $i)
                    $il.Emit([OpCodes]::Ldelem_Ref)
                }
            }
            Null { $il.Emit([OpCodes]::Ldnull) }
            Const { $il.Emit([OpCodes]::Ldsfld, $this.Global($term.Data)) }
            { $_ -in 'Shift','Pack' } {
                if ($term.Kind -eq 'Shift') {
                    $this.Emit($frame, $parts[0])
                    $il.Emit([OpCodes]::Castclass, $this.Value)
                    $node = $il.DeclareLocal($this.Value)
                    $il.Emit([OpCodes]::Stloc, $node)
                    $il.Emit([OpCodes]::Ldloc, $node)
                    $this.Load($il, 'Tag')
                    $il.Emit([OpCodes]::Ldc_I4, [int]$term.Data)
                    $il.Emit([OpCodes]::Add)
                    foreach ($item in 'Name','Fields') {
                        $il.Emit([OpCodes]::Ldloc, $node)
                        $this.Load($il, $item)
                    }
                } else {
                    $il.Emit([OpCodes]::Ldc_I4, [int]$term.Data.Tag)
                    $il.Emit([OpCodes]::Ldstr, [string]$term.Data.Ref.Data.Name)
                    $this.Vector($frame, $parts)
                }
                $il.Emit([OpCodes]::Newobj, $this.Pack)
            }
            Binary {
                $this.Emit($frame, $parts[0])
                $il.Emit([OpCodes]::Castclass, $this.Binary)
                $this.Emit($frame, $parts[1])
                $this.Emit($frame, $parts[2])
                $il.Emit([OpCodes]::Tailcall)
                $il.Emit([OpCodes]::Callvirt, $this.Binary.GetMethod('Invoke'))
            }
            Lam {
                $body = $parts[1]
                $vars = @($term.Data)
                if ($body.Kind -eq 'Lam' -and !$frame.Erase[$term.Data] -and !$frame.Erase[$body.Data]) {
                    $this.BinaryAdapters()
                    $vars += $body.Data
                    $body = $body.Kids[1]
                }
                $fn = $this.Compile($body, $frame.Erase, $frame, $vars)
                $target = $frame.Captured ? $il : $this.Init
                if (!$frame.Captured) { $target.Emit([OpCodes]::Ldnull) }
                $target.Emit([OpCodes]::Ldftn, $fn)
                if ($vars.Length -eq 2) {
                    $target.Emit([OpCodes]::Newobj, $this.Binary.GetConstructors()[0])
                    $target.Emit([OpCodes]::Ldftn, $this.Curry)
                }
                $target.Emit([OpCodes]::Newobj, $this.Closure.GetConstructors()[0])
                if (!$frame.Captured) { $il.Emit([OpCodes]::Ldsfld, $this.Store("closed.$($fn.Name)")) }
            }
            Let {
                $rhs = $parts[0]
                if ($rhs.Kind -eq 'Const' -or ($rhs.Kind -eq 'Lam' -and
                    (Get-Uses $parts[1] $term.Data $frame.Erase) -eq 1)) {
                    $frame.Inline[$term.Data] = $rhs
                } elseif ($frame.Erase[$rhs] -isnot [bool]) {
                    $this.Emit($frame, $parts[0])
                    $local = $frame.Locals[$term.Data] = $il.DeclareLocal([object])
                    $il.Emit([OpCodes]::Stloc, $local)
                }
                $this.Emit($frame, $parts[1], $tail)
            }
            { $_ -in 'App','Elim' } { $this.Apply($frame, $term, @(), $tail) }
            default { throw "Cannot lower $($term.Kind)" }
        }
    }

    [void] Field([ILGenerator] $il, [LocalBuilder] $major, [int] $index) {
        if ($index -lt 0) {
            $il.Emit([OpCodes]::Ldnull)
            return
        }
        $il.Emit([OpCodes]::Ldloc, $major)
        $this.Load($il, 'Fields')
        $il.Emit([OpCodes]::Ldc_I4, $index)
        $il.Emit([OpCodes]::Ldelem_Ref)
    }

    # Each arm leaves one result above any pending operands. Tail arms
    # return directly. The last arm falls through to the caller's ret or join.
    [void] Branches($frame, $layout, $vars, [bool] $tail) {
        $il = $frame.IL
        $ctors = $layout.Branches
        $extra = @($vars | Select-Object -Skip 1)
        $major = $il.DeclareLocal($this.Value)
        $join = $il.DefineLabel()
        $labels = [Label[]]@(foreach ($ctor in $ctors) { $il.DefineLabel() })
        $il.Emit([OpCodes]::Castclass, $this.Value)
        $il.Emit([OpCodes]::Dup)
        $il.Emit([OpCodes]::Stloc, $major)
        $this.Load($il, 'Tag')
        $il.Emit([OpCodes]::Switch, $labels)
        $il.Emit([OpCodes]::Newobj, [InvalidOperationException].GetConstructor([type[]]@()))
        $il.Emit([OpCodes]::Throw)
        foreach ($branch in $ctors) {
            $il.MarkLabel($labels[$branch.Tag])
            foreach ($var in $branch.Slots.Keys) {
                $local = $frame.Locals[$var] = $il.DeclareLocal([object])
                $this.Field($il, $major, $branch.Slots[$var])
                $il.Emit([OpCodes]::Stloc, $local)
            }
            # Share repeated induction results with a let. Leave a single
            # use in place so a recursive call can stay in tail position.
            $saved = $frame.Inline
            $frame.Inline = $saved.Clone()
            $arm = Set-Arguments $branch.Arm ($branch.Arguments + $extra) $frame.Erase $frame.Inline
            foreach ($var in @($frame.Inline.Keys)) {
                $arg = $frame.Inline[$var]
                if ($arg.Kind -notin 'App','Lam' -or (Get-Uses $arm $var $frame.Erase) -lt 2) { continue }
                # Let a nested match decide which branch needs the child.
                if ($arm.Kind -eq 'Elim' -and !(Get-Uses $frame.Erase[$arm].Major $var $frame.Erase)) { continue }
                $frame.Inline.Remove($var)
                $arm = New-Node Let $var @($arg, $arm)
            }
            $this.Emit($frame, $arm, $tail)
            $frame.Inline = $saved
            if ($branch -eq $ctors[-1]) { break }
            if ($tail) { $il.Emit([OpCodes]::Ret) }
            else { $il.Emit([OpCodes]::Br, $join) }
        }
        $il.MarkLabel($join)
    }
}

# Both disk output and prompt execution use the same term compiler.
function Save-CoreModule($world, $entries, $name, $bytes, $path) {
    $builder = [PersistedAssemblyBuilder]::new([AssemblyName]::new($name), [object].Assembly, $null)
    $emitter = [Emitter]::new($world, $builder)
    $main = $emitter.Program.DefineMethod('Main', 'Public,Static', [void], [type[]]@())
    $body = $main.GetILGenerator()
    $body.Emit([OpCodes]::Call, $emitter.Initialize)
    foreach ($entry in $entries) {
        if ($entry -is [string]) { $body.Emit([OpCodes]::Ldstr, $entry) }
        else { $body.Emit([OpCodes]::Call, $emitter.Compile($entry.Term, $entry.Erase, $null, @())) }
        $body.Emit([OpCodes]::Call, [Console].GetMethod('WriteLine', [type[]]@([object])))
    }
    $body.Emit([OpCodes]::Ret)
    $emitter.Init.Emit([OpCodes]::Ret)
    $null = $emitter.Program.CreateType()

    $il = $data = $null
    $metadata = $builder.GenerateMetadata([ref]$il, [ref]$data)
    $resources = [BlobBuilder]::new()
    $resources.WriteInt32($bytes.Length)
    $resources.WriteBytes($bytes)
    $null = $metadata.AddManifestResource('Public', $metadata.GetOrAddString('PwshDT'), [EntityHandle]::new(), 0)
    $entryPoint = [MetadataTokens]::MethodDefinitionHandle($main.MetadataToken -band 0x00ffffff)
    $pe = [ManagedPEBuilder]::new([PEHeaderBuilder]::CreateExecutableHeader(), [MetadataRootBuilder]::new($metadata),
        $il, $data, $resources, $null, $null, 0, $entryPoint, 'ILOnly', $null)
    $image = [BlobBuilder]::new()
    $null = $pe.Serialize($image)
    [IO.File]::WriteAllBytes($path, $image.ToArray())
    $version = [Environment]::Version
    $config = @{ runtimeOptions = @{
        tfm = "net$($version.Major).$($version.Minor)"
        framework = @{ name = 'Microsoft.NETCore.App'; version = "$($version.Major).$($version.Minor).0" }
        rollForward = 'LatestMajor'
    }} | ConvertTo-Json -Depth 3
    [IO.File]::WriteAllText([IO.Path]::ChangeExtension($path, '.runtimeconfig.json'), $config)
}

function Invoke-Core($entries, $world) {
    if (!$entries.Where({ $_ -isnot [string] }, 'First').Count) { return $entries }
    $assembly = [AssemblyBuilder]::DefineDynamicAssembly([AssemblyName]::new('PwshDT'), 'RunAndCollect')
    $emitter = [Emitter]::new($world, $assembly)
    $outputs = foreach ($entry in $entries) {
        if ($entry -is [string]) { $entry }
        else { $emitter.Compile($entry.Term, $entry.Erase, $null, @()) }
    }
    $emitter.Init.Emit([OpCodes]::Ret)
    $type = $emitter.Program.CreateType()
    $null = $type.GetMethod('Initialize').Invoke($null, $null)
    foreach ($output in $outputs) {
        if ($output -is [string]) { $output; continue }
        $result = $type.GetMethod($output.Name).CreateDelegate([Func[object]]).Invoke()
        $result
    }
}
