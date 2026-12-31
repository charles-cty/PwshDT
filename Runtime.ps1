using namespace System.Reflection
using namespace System.Reflection.Emit

# Keep JIT values in a shared assembly. A result held at the prompt must
# not keep the program, its code and all its globals alive.
$valueType = $null
function Get-ValueType($module = $null) {
    $shared = $null -eq $module
    if ($shared) {
        if ($valueType) { return $valueType }
        $module = [AssemblyBuilder]::DefineDynamicAssembly([AssemblyName]::new('PwshDT.Runtime'), 'RunAndCollect').DefineDynamicModule('Data')
    }
    $value = $module.DefineType('DtValue', 'Public,Sealed')
    $types = [type[]]@([int], [string], [object[]])
    $ctor = $value.DefineConstructor('Public', 'Standard', $types)
    $il = $ctor.GetILGenerator()
    $il.Emit([OpCodes]::Ldarg_0)
    $il.Emit([OpCodes]::Call, [object].GetConstructor([type[]]@()))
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
    Add-ValueDisplay $value $fields
    $node = $value.CreateType()
    if ($shared) { $script:valueType = $node }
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
