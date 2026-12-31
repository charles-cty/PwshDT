using namespace System.Reflection
using namespace System.Reflection.Emit
using module ./Core.psm1
using module ./Kernel.psm1
Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

class DtValue {
    [int] $Tag
    [string] $Name
    [object[]] $Fields

    DtValue([int] $tag, [string] $name, [object[]] $fields) {
        $this.Tag = $tag
        $this.Name = $name
        $this.Fields = $fields
    }

    [string] ToString() {
        if (!$this.Fields.Length) { return $this.Name }
        return "($($this.Name) $($this.Fields -join ' '))"
    }
}

# Each lambda is a static method (environment, argument) -> object.
# A closed delegate supplies its first argument. The JIT sees only IL.
class Emitter {
    [TypeBuilder] $Program
    [hashtable] $Globals = @{}
    [int] $Serial
    [type] $Closure = [Func[object,object]]

    Emitter() {
        $name = [AssemblyName]::new('PwshDT')
        $assembly = [AssemblyBuilder]::DefineDynamicAssembly($name, 'RunAndCollect')
        $this.Program = $assembly.DefineDynamicModule('Code').DefineType('Program', 'Public')
    }

    [MethodBuilder] Method([type[]] $parameters) {
        $this.Serial++
        return $this.Program.DefineMethod("term$($this.Serial)", 'Public,Static', [object], $parameters)
    }

    # Emit each global once. A constructor is a curried function that
    # packs only its fields. Type parameters have no slot in the value.
    [MethodBuilder] Global([Term] $term) {
        if ($this.Globals[$term]) { return $this.Globals[$term] }
        $method = $this.Method(@())
        $this.Globals[$term] = $method
        $il = $method.GetILGenerator()
        $body = $term.Value
        if ($term.Kind -ne 'Def') {
            $binders = (Get-Telescope $term.Type).Binders
            $body = New-Node Sort 0
            if ($term.Kind -eq 'Ctor') {
                $fields = @(foreach ($b in ($binders | Select-Object -Skip $term.Info.Offset)) { $b.Data })
                $body = New-Node Pack $term $fields
            }
            for ($i = $binders.Length - 1; $i -ge 0; $i--) {
                $body = New-Node Lam $binders[$i].Data @($binders[$i].Kids[0], $body)
            }
        }
        $this.Emit($il, $body, @())
        $il.Emit([OpCodes]::Ret)
        return $method
    }

    [void] Vector([ILGenerator] $il, $elements, $vars) {
        $il.Emit([OpCodes]::Ldc_I4, [int]$elements.Length)
        $il.Emit([OpCodes]::Newarr, [object])
        for ($i = 0; $i -lt $elements.Length; $i++) {
            $il.Emit([OpCodes]::Dup)
            $il.Emit([OpCodes]::Ldc_I4, $i)
            $this.Emit($il, $elements[$i], $vars)
            $il.Emit([OpCodes]::Stelem_Ref)
        }
    }

    [void] Emit([ILGenerator] $il, [Term] $term, [Term[]] $vars) {
        $parts = $term.Kids
        switch ($term.Kind) {
            Var {
                $i = [array]::IndexOf($vars, $term)
                if ($i -lt 0) { throw "Missing local $term" }
                if ($i -eq $vars.Length - 1) { $il.Emit([OpCodes]::Ldarg_1) }
                else {
                    $il.Emit([OpCodes]::Ldarg_0)
                    $il.Emit([OpCodes]::Ldc_I4, $i)
                    $il.Emit([OpCodes]::Ldelem_Ref)
                }
            }
            { $_ -in 'Def','Family','Ctor' } { $il.Emit([OpCodes]::Call, $this.Global($term)) }
            { $_ -in 'Pi','Sort' } { $il.Emit([OpCodes]::Ldnull) }
            Pack {
                $il.Emit([OpCodes]::Ldc_I4, [int]$term.Data.Info.Tag)
                $il.Emit([OpCodes]::Ldstr, [string]$term.Data.Data)
                $this.Vector($il, $parts, $vars)
                $il.Emit([OpCodes]::Newobj, [DtValue].GetConstructors()[0])
            }
            Lam {
                $fn = $this.Method(@([object[]], [object]))
                $body = $fn.GetILGenerator()
                $this.Emit($body, $parts[1], $vars + $term.Data)
                $body.Emit([OpCodes]::Ret)
                $this.Vector($il, $vars, $vars)
                $il.Emit([OpCodes]::Ldftn, $fn)
                $il.Emit([OpCodes]::Newobj, $this.Closure.GetConstructors()[0])
            }
            { $_ -in 'Let','App' } {
                $fn, $arg = $parts
                if ($term.Kind -eq 'Let') {
                    $arg = $parts[0]
                    $fn = New-Node Lam $term.Data $parts
                }
                $this.Emit($il, $fn, $vars)
                $il.Emit([OpCodes]::Castclass, $this.Closure)
                $this.Emit($il, $arg, $vars)
                $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
            }
            { $_ -in 'Match','Fold' } {
                $method = $this.Method(@([object[]], [object]))
                $this.Branches($method, $term, $vars + (New-Node Var major))
                $this.Vector($il, $vars, $vars)
                $this.Emit($il, $parts[0], $vars)
                $il.Emit([OpCodes]::Call, $method)
            }
            default { throw "Cannot lower $($term.Kind)" }
        }
    }

    [void] Field([ILGenerator] $il, [int] $index) {
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Castclass, [DtValue])
        $il.Emit([OpCodes]::Callvirt, [DtValue].GetProperty('Fields').GetMethod)
        $il.Emit([OpCodes]::Ldc_I4, $index)
        $il.Emit([OpCodes]::Ldelem_Ref)
    }

    [void] Branches([MethodBuilder] $method, $term, $vars) {
        $il = $method.GetILGenerator()
        $ctors = $term.Data.Constructors
        $labels = [Label[]]@(foreach ($ctor in $ctors) { $il.DefineLabel() })
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Castclass, [DtValue])
        $il.Emit([OpCodes]::Callvirt, [DtValue].GetProperty('Tag').GetMethod)
        $il.Emit([OpCodes]::Switch, $labels)
        $il.Emit([OpCodes]::Newobj, [InvalidOperationException].GetConstructor([type[]]@()))
        $il.Emit([OpCodes]::Throw)
        foreach ($ctor in $ctors) {
            $info = $ctor.Info
            $il.MarkLabel($labels[$info.Tag])
            $this.Emit($il, $term.Kids[2 + $info.Tag], $vars)
            for ($i = 0; $i -lt $info.Arity - $info.Offset; $i++) {
                $il.Emit([OpCodes]::Castclass, $this.Closure)
                $this.Field($il, $i)
                $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
            }
            if ($term.Kind -eq 'Fold') {
                foreach ($i in $info.Recursive) {
                    $il.Emit([OpCodes]::Castclass, $this.Closure)
                    $il.Emit([OpCodes]::Ldarg_0)
                    $this.Field($il, $i)
                    $il.Emit([OpCodes]::Call, $method)
                    $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
                }
            }
            $il.Emit([OpCodes]::Ret)
        }
    }
}

function Invoke-Core($term) {
    $emitter = [Emitter]::new()
    $entry = $emitter.Method(@())
    $il = $entry.GetILGenerator()
    $emitter.Emit($il, $term, @())
    $il.Emit([OpCodes]::Ret)
    $type = $emitter.Program.CreateType()
    $type.GetMethod($entry.Name).CreateDelegate([Func[object]]).Invoke()
}
