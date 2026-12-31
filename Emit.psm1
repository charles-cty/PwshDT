using namespace System.Reflection
using namespace System.Reflection.Emit
using namespace System.Reflection.Metadata
using namespace System.Reflection.Metadata.Ecma335
using namespace System.Reflection.PortableExecutable
using module ./Core.psm1
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

# Keep JIT values in a shared assembly. A result held at the prompt must
# not keep the program, its code and all its globals alive.
$valueTypes = @{}
function Get-ValueType([type] $base) {
    if ($valueTypes[$base]) { return $valueTypes[$base] }
    $name = [AssemblyName]::new($base -eq [object] ? 'PwshDT.Runtime' : 'PwshDT.Linked')
    $module = [AssemblyBuilder]::DefineDynamicAssembly($name, 'RunAndCollect').DefineDynamicModule('Data')
    $value = $module.DefineType('DtValue', 'Public,Sealed', $base)
    $types = [type[]]@([int], [string], [object[]])
    $ctor = $value.DefineConstructor('Public', 'Standard', $types)
    $il = $ctor.GetILGenerator()
    $il.Emit([OpCodes]::Ldarg_0)
    if ($base -ne [object]) {
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Ldarg_2)
        $il.Emit([OpCodes]::Ldarg_3)
    }
    $il.Emit([OpCodes]::Call, $base.GetConstructors()[0])
    $fields = @{}
    $names = 'Tag','Name','Fields'
    for ($i = 0; $i -lt $names.Count; $i++) {
        $name = $names[$i]
        $fields[$name] = $value.DefineField($name, $types[$i], 'Public,InitOnly')
        $il.Emit([OpCodes]::Ldarg_0)
        $il.Emit([OpCodes]::Ldarg_S, [byte]($i + 1))
        $il.Emit([OpCodes]::Stfld, $fields[$name])
    }
    $il.Emit([OpCodes]::Ret)
    $il = $value.DefineMethod('Pack', 'Public,Static', [object], $types).GetILGenerator()
    $il.Emit([OpCodes]::Ldarg_0)
    $il.Emit([OpCodes]::Ldarg_1)
    $il.Emit([OpCodes]::Ldarg_2)
    $il.Emit([OpCodes]::Newobj, $ctor)
    $il.Emit([OpCodes]::Ret)
    Add-ValueDisplay $value $fields
    $node = $value.CreateType()
    $valueTypes[$base] = $node
    $node
}

# Emit an iterative preorder printer. Each node leaves its children and
# closing parenthesis on the stack, in reverse order. Nulls are erased.
function Add-ValueDisplay($value, $fields) {
    $show = $value.DefineMethod('ToString', 'Public,Virtual', [string], [type[]]@())
    $il = $show.GetILGenerator()
    $stack = [Collections.Generic.Stack[object]]
    $push = $stack.GetMethod('Push')
    $pop = $stack.GetMethod('Pop')
    $append = [Text.StringBuilder].GetMethod('Append', [type[]]@([object]))
    $pending = $il.DeclareLocal($stack)
    $item = $il.DeclareLocal([object])
    $node = $il.DeclareLocal($value)
    $kids = $il.DeclareLocal([object[]])
    $index = $il.DeclareLocal([int])
    $visit = $il.DefineLabel()
    $write = $il.DefineLabel()
    $child = $il.DefineLabel()
    $name = $il.DefineLabel()

    # Keep the builder on the evaluation stack throughout the loop.
    $il.Emit([OpCodes]::Newobj, [Text.StringBuilder].GetConstructor([type[]]@()))
    $il.Emit([OpCodes]::Newobj, $stack.GetConstructor([type[]]@()))
    $il.Emit([OpCodes]::Stloc, $pending)
    $il.Emit([OpCodes]::Ldloc, $pending)
    $il.Emit([OpCodes]::Ldarg_0)
    $il.Emit([OpCodes]::Callvirt, $push)
    $il.MarkLabel($visit)
    $il.Emit([OpCodes]::Ldloc, $pending)
    $il.Emit([OpCodes]::Callvirt, $pop)
    $il.Emit([OpCodes]::Stloc, $item)
    $il.Emit([OpCodes]::Ldloc, $item)
    $il.Emit([OpCodes]::Isinst, $value)
    $il.Emit([OpCodes]::Stloc, $node)
    $il.Emit([OpCodes]::Ldloc, $node)
    $il.Emit([OpCodes]::Brfalse, $write)

    $il.Emit([OpCodes]::Ldloc, $node)
    $il.Emit([OpCodes]::Ldfld, $fields.Fields)
    $il.Emit([OpCodes]::Call, [Linq.Enumerable].GetMethod('OfType').MakeGenericMethod([object]))
    $il.Emit([OpCodes]::Call, [Linq.Enumerable].GetMethod('ToArray').MakeGenericMethod([object]))
    $il.Emit([OpCodes]::Stloc, $kids)
    $il.Emit([OpCodes]::Ldloc, $kids)
    $il.Emit([OpCodes]::Ldlen)
    $il.Emit([OpCodes]::Conv_I4)
    $il.Emit([OpCodes]::Stloc, $index)
    $il.Emit([OpCodes]::Ldloc, $index)
    $il.Emit([OpCodes]::Brfalse, $name)
    $il.Emit([OpCodes]::Ldstr, '(')
    $il.Emit([OpCodes]::Callvirt, $append)
    $il.Emit([OpCodes]::Ldloc, $pending)
    $il.Emit([OpCodes]::Ldstr, ')')
    $il.Emit([OpCodes]::Callvirt, $push)
    $il.MarkLabel($child)
    $il.Emit([OpCodes]::Ldloc, $pending)
    $il.Emit([OpCodes]::Ldloc, $kids)
    $il.Emit([OpCodes]::Ldloc, $index)
    $il.Emit([OpCodes]::Ldc_I4_1)
    $il.Emit([OpCodes]::Sub)
    $il.Emit([OpCodes]::Dup)
    $il.Emit([OpCodes]::Stloc, $index)
    $il.Emit([OpCodes]::Ldelem_Ref)
    $il.Emit([OpCodes]::Callvirt, $push)
    $il.Emit([OpCodes]::Ldloc, $pending)
    $il.Emit([OpCodes]::Ldstr, ' ')
    $il.Emit([OpCodes]::Callvirt, $push)
    $il.Emit([OpCodes]::Ldloc, $index)
    $il.Emit([OpCodes]::Brtrue, $child)

    $il.MarkLabel($name)
    $il.Emit([OpCodes]::Ldloc, $node)
    $il.Emit([OpCodes]::Ldfld, $fields.Name)
    $il.Emit([OpCodes]::Stloc, $item)
    $il.MarkLabel($write)
    $il.Emit([OpCodes]::Ldloc, $item)
    $il.Emit([OpCodes]::Callvirt, $append)
    $il.Emit([OpCodes]::Ldloc, $pending)
    $il.Emit([OpCodes]::Callvirt, $stack.GetProperty('Count').GetMethod)
    $il.Emit([OpCodes]::Brtrue, $visit)
    $il.Emit([OpCodes]::Callvirt, [object].GetMethod('ToString'))
    $il.Emit([OpCodes]::Ret)
}

# Count uses along one execution path. Mutually exclusive arms can
# each keep a single tail call without forcing the child on entry.
function Get-Uses($term, $var, $erase) {
    if ($erase[$term] -is [bool]) { return 0 }
    if ($term -eq $var) { return 1 }
    if ($term.Kind -eq 'Elim') {
        $layout = $erase[$term]
        $most = 0
        foreach ($branch in $layout.Branches) {
            $most = [Math]::Max($most, (Get-Uses $branch.Arm $var $erase))
        }
        return $most + (Get-Uses $layout.Major $var $erase)
    }
    $count = 0
    foreach ($kid in $term.Kids) { $count += Get-Uses $kid $var $erase }
    $count
}

# Each lambda is a static method (environment, argument) -> object.
# A closed delegate supplies its first argument. The JIT sees only IL.
class Emitter {
    [TypeBuilder] $Program
    [hashtable] $Globals = @{}
    [int] $Serial
    [type] $Closure = [Func[object,object]]

    [hashtable] $World
    [ILGenerator] $Init

    [type] $Value
    [ConstructorInfo] $Pack
    [FieldBuilder] $Factory
    [bool] $Legacy

    Emitter($world, $assembly) {
        $this.World = $world
        $module = $assembly.DefineDynamicModule('Code')
        $imports = $world.Values.Where({ $_['Runtime'] })
        $linked = $assembly -is [PersistedAssemblyBuilder] -or $imports.Count
        $this.Legacy = $imports.Where({ !$_.Runtime.DeclaringType.GetField('Pack') }, 'First').Count
        $base = $linked ? [Tuple[int,string,object[]]] : [object]
        $node = Get-ValueType $base
        $this.Pack = $node.GetConstructors()[0]
        $this.Value = $linked ? $base : $node
        $this.Program = $module.DefineType('Program', 'Public')
        if ($assembly -is [PersistedAssemblyBuilder]) {
            $this.Factory = $this.Program.DefineField('Pack', [Func[int,string,object[],object]], 'Public,Static')
        }
        $initMethod = $this.Program.DefineMethod('Initialize', 'Public,Static', [void], [type[]]@())
        $this.Init = $initMethod.GetILGenerator()
    }

    [void] Load([ILGenerator] $il, [string] $name) {
        if ($this.Value -eq $this.Pack.DeclaringType) {
            $il.Emit([OpCodes]::Ldfld, $this.Value.GetField($name))
        } else {
            $item = @{ Tag = 'Item1'; Name = 'Item2'; Fields = 'Item3' }[$name]
            $il.Emit([OpCodes]::Callvirt, $this.Value.GetProperty($item).GetMethod)
        }
    }

    # Emit the body first. Each free variable gets a slot on first use.
    # Loading those slots in the caller also handles nested captures.
    # Locals maps each binder to a local, the argument (-1), or a capture (0 and up).
    [MethodBuilder] Compile([Term] $term, $erase, $caller) {
        $parameters = [type[]]@()
        if ($caller) { $parameters = [type[]]@([object[]], [object]) }
        $this.Serial++
        $method = $this.Program.DefineMethod("term$($this.Serial)", 'Public,Static', [object], $parameters)
        $frame = @{
            IL = $method.GetILGenerator()
            Erase = $erase
            Locals = @{}
            Free = [Collections.Generic.List[Term]]::new()
            Inline = if ($caller) { $caller.Inline.Clone() } else { @{} }
        }
        if ($caller -and $term.Kind -eq 'Elim') {
            $this.Branches($method, $term, $frame)
        } else {
            if ($caller) {
                $frame.Locals[$term.Data] = -1
                $term = $term.Kids[1]
            }
            $this.Emit($frame, $term, $true)
            $frame.IL.Emit([OpCodes]::Ret)
        }
        if ($frame.Free.Count) {
            if (!$caller) { throw 'Free variable in closed term' }
            $this.Vector($caller, $frame.Free)
        } elseif ($caller) { $caller.IL.Emit([OpCodes]::Ldnull) }
        return $method
    }

    # Referenced declarations form a DAG. Emit dependencies first so the
    # type initializer constructs each global value exactly once.
    [FieldBuilder] Global([Symbol] $sym) {
        if ($this.Globals[$sym]) { return $this.Globals[$sym] }
        $decl = $this.World[$sym]
        if ($decl['Runtime']) {
            $slot = $this.Program.DefineField("in.$sym", [object], 'Public,Static')
            $this.Globals[$sym] = $slot
            return $slot
        }
        if ($decl.Kind -eq 'Ctor') {
            $fields = @(for ($i = 0; $i -lt $decl.Fields.Length; $i++) {
                if ($decl.Fields[$i] -ge 0) { $decl.Binders[$decl.Offset + $i].Variable }
            })
            $body = New-Abstraction Lam $decl.Binders (New-Node Pack $decl $fields)
            $method = $this.Compile($body, @{}, $null)
        } elseif ($decl.Kind -in 'Quot.mk','Quot.lift') {
            # Represent a quotient by its representative. The kernel
            # has already checked that the lifted function respects r.
            $binders = (Get-Telescope $decl.Type).Binders
            $body = $binders[-1].Variable
            if ($decl.Kind -eq 'Quot.lift') { $body = New-Application $binders[3].Variable $body }
            $method = $this.Compile((New-Abstraction Lam $binders $body), @{}, $null)
        } else { $method = $this.Compile($decl.Body, $decl.Erase, $null) }
        $field = $this.Program.DefineField($method.Name, [object], 'Public,Static')
        $this.Init.Emit([OpCodes]::Call, $method)
        $this.Init.Emit([OpCodes]::Stsfld, $field)
        $this.Globals[$sym] = $field
        return $field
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

    # Preserve arity across instantiations. Types and proofs occupy null slots.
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
                elseif ($i -eq -1) { $il.Emit([OpCodes]::Ldarg_1) }
                else {
                    $il.Emit([OpCodes]::Ldarg_0)
                    $il.Emit([OpCodes]::Ldc_I4, $i)
                    $il.Emit([OpCodes]::Ldelem_Ref)
                }
            }
            Null { $il.Emit([OpCodes]::Ldnull) }
            Const { $il.Emit([OpCodes]::Ldsfld, $this.Global($term.Data)) }
            { $_ -in 'Shift','Pack' } {
                if ($this.Factory) { $il.Emit([OpCodes]::Ldsfld, $this.Factory) }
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
                if ($this.Factory) { $il.Emit([OpCodes]::Callvirt, $this.Factory.FieldType.GetMethod('Invoke')) }
                else { $il.Emit([OpCodes]::Newobj, $this.Pack) }
            }
            Lam {
                $fn = $this.Compile($term, $frame.Erase, $frame)
                $il.Emit([OpCodes]::Ldftn, $fn)
                $il.Emit([OpCodes]::Newobj, $this.Closure.GetConstructors()[0])
            }
            Let {
                if ($frame.Erase[$parts[0]] -isnot [bool]) {
                    $this.Emit($frame, $parts[0])
                    $local = $frame.Locals[$term.Data] = $il.DeclareLocal([object])
                    $il.Emit([OpCodes]::Stloc, $local)
                }
                $this.Emit($frame, $parts[1], $tail)
            }
            App {
                $this.Emit($frame, $parts[0])
                $il.Emit([OpCodes]::Castclass, $this.Closure)
                $this.Emit($frame, $parts[1])
                if ($tail) { $il.Emit([OpCodes]::Tailcall) }
                $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
            }
            Elim {
                $method = $this.Compile($term, $frame.Erase, $frame)
                $this.Emit($frame, $layout.Major)
                if ($tail) { $il.Emit([OpCodes]::Tailcall) }
                $il.Emit([OpCodes]::Call, $method)
            }
            default { throw "Cannot lower $($term.Kind)" }
        }
    }

    [void] Field([ILGenerator] $il, [int] $index) {
        if ($index -lt 0) {
            $il.Emit([OpCodes]::Ldnull)
            return
        }
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Castclass, $this.Value)
        $this.Load($il, 'Fields')
        $il.Emit([OpCodes]::Ldc_I4, $index)
        $il.Emit([OpCodes]::Ldelem_Ref)
    }

    [void] Branches([MethodBuilder] $method, $term, $frame) {
        $il = $frame.IL
        $layout = $frame.Erase[$term]
        $ctors = $layout.Branches
        $self = $il.DeclareLocal([object])
        $frame.Locals[$layout.Self] = $self
        $il.Emit([OpCodes]::Ldarg_0)
        $il.Emit([OpCodes]::Ldftn, $method)
        $il.Emit([OpCodes]::Newobj, $this.Closure.GetConstructors()[0])
        $il.Emit([OpCodes]::Stloc, $self)
        $labels = [Label[]]@(foreach ($ctor in $ctors) { $il.DefineLabel() })
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Castclass, $this.Value)
        $this.Load($il, 'Tag')
        $il.Emit([OpCodes]::Switch, $labels)
        $il.Emit([OpCodes]::Newobj, [InvalidOperationException].GetConstructor([type[]]@()))
        $il.Emit([OpCodes]::Throw)
        foreach ($branch in $ctors) {
            $il.MarkLabel($labels[$branch.Tag])
            foreach ($var in $branch.Slots.Keys) {
                $local = $frame.Locals[$var] = $il.DeclareLocal([object])
                $this.Field($il, $branch.Slots[$var])
                $il.Emit([OpCodes]::Stloc, $local)
            }
            # Share repeated induction results with a let. Leave a single
            # use in place so a recursive call can stay in tail position.
            $shared = @()
            $arm = $branch.Arm
            foreach ($arg in $branch.Arguments) {
                if ($arm.Kind -eq 'Lam') {
                    if ($arg.Kind -ne 'Var' -and (Get-Uses $arm.Kids[1] $arm.Data $frame.Erase) -gt 1) {
                        $shared += @{ Variable = $arm.Data; Domain = $arg }
                    } else { $frame.Inline[$arm.Data] = $arg }
                    $arm = $arm.Kids[1]
                } else { $arm = New-Application $arm $arg }
            }
            $this.Emit($frame, (New-Abstraction Let $shared $arm), $true)
            $il.Emit([OpCodes]::Ret)
        }
    }
}

# Link values by declaration name. Delegates can therefore cross load
# contexts without binding a permanent assembly name in the host.
function Initialize-Program($type, $world) {
    # DLLs construct the same shared nodes as the caller. Otherwise host
    # reflection on a result can pin the whole collectible module.
    $factory = $type.GetField('Pack')
    if ($factory) {
        $node = Get-ValueType ([Tuple[int,string,object[]]])
        $factory.SetValue($null, $node.GetMethod('Pack').CreateDelegate($factory.FieldType))
    }
    foreach ($symbol in $world.Keys) {
        $field = $world[$symbol]['Runtime']
        if ($field) {
            $slot = $type.GetField("in.$symbol")
            if ($slot) { $slot.SetValue($null, $field.GetValue($null)) }
        }
    }
    $null = $type.GetMethod('Initialize').Invoke($null, $null)
}

function Save-CoreModule($world, $symbols, $name, $bytes, $path) {
    $builder = [PersistedAssemblyBuilder]::new([AssemblyName]::new($name), [object].Assembly, $null)
    $emitter = [Emitter]::new($world, $builder)
    foreach ($symbol in $symbols) {
        $decl = $world[$symbol]
        if ($decl.Kind -notin 'Def','Opaque','Ctor' -or $decl['Noncomputable']) { continue }
        if ($decl.Kind -ne 'Ctor' -and $decl.Erase[$decl.Body] -is [bool]) { continue }
        $slot = $emitter.Program.DefineField("out.$symbol", [object], 'Public,Static')
        $emitter.Init.Emit([OpCodes]::Ldsfld, $emitter.Global($symbol))
        $emitter.Init.Emit([OpCodes]::Stsfld, $slot)
    }
    $emitter.Init.Emit([OpCodes]::Ret)
    $null = $emitter.Program.CreateType()

    # Generate the IL and managed resource sections in the same PE.
    $il = $data = $null
    $metadata = $builder.GenerateMetadata([ref]$il, [ref]$data)
    $resources = [BlobBuilder]::new()
    $resources.WriteInt32($bytes.Length)
    $resources.WriteBytes($bytes)
    $null = $metadata.AddManifestResource('Public', $metadata.GetOrAddString('PwshDT'), [EntityHandle]::new(), 0)
    $pe = [ManagedPEBuilder]::new([PEHeaderBuilder]::CreateLibraryHeader(), [MetadataRootBuilder]::new($metadata),
        $il, $data, $resources, $null, $null, 0, [MethodDefinitionHandle]::new(), 'ILOnly', $null)
    $image = [BlobBuilder]::new()
    $null = $pe.Serialize($image)
    [IO.File]::WriteAllBytes($path, $image.ToArray())
}

# Older DLLs return plain tuples. Adapt those results only at the prompt.
# A reference map preserves sharing even across separate run entries.
function ConvertFrom-LegacyValue($value) {
    if ($value -isnot [Tuple[int,string,object[]]]) { return $value }
    if ($seen.ContainsKey($value)) { return $seen[$value] }
    $fields = $value.Item3.Clone()
    for ($i = 0; $i -lt $fields.Length; $i++) {
        $fields[$i] = ConvertFrom-LegacyValue $fields[$i]
    }
    $seen[$value] = $emitter.Pack.Invoke(@($value.Item1, $value.Item2, $fields))
    $seen[$value]
}

function Invoke-Core($entries, $world) {
    if (!$entries.Where({ $_ -isnot [string] }, 'First').Count) { return $entries }
    $assembly = [AssemblyBuilder]::DefineDynamicAssembly([AssemblyName]::new('PwshDT'), 'RunAndCollect')
    $emitter = [Emitter]::new($world, $assembly)
    $outputs = foreach ($entry in $entries) {
        if ($entry -is [string]) { $entry }
        else { $emitter.Compile($entry.Term, $entry.Erase, $null) }
    }
    $emitter.Init.Emit([OpCodes]::Ret)
    $type = $emitter.Program.CreateType()
    Initialize-Program $type $world
    if ($emitter.Legacy) {
        $seen = [hashtable]::new([Collections.Generic.ReferenceEqualityComparer]::Instance)
    }
    foreach ($output in $outputs) {
        if ($output -is [string]) { $output; continue }
        $result = $type.GetMethod($output.Name).CreateDelegate([Func[object]]).Invoke()
        if ($emitter.Legacy) { ConvertFrom-LegacyValue $result }
        else { $result }
    }
}
