using namespace System.Reflection
using namespace System.Reflection.Emit
using module ./Core.psm1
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
        $visible = $this.Fields.Where({ $null -ne $_ })
        if (!$visible.Count) { return $this.Name }
        return "($($this.Name) $($visible -join ' '))"
    }
}

# Each lambda is a static method (environment, argument) -> object.
# A closed delegate supplies its first argument. The JIT sees only IL.
class Emitter {
    [TypeBuilder] $Program
    [hashtable] $Globals = @{}
    [int] $Serial
    [type] $Closure = [Func[object,object]]

    [hashtable] $World
    [hashtable] $Code
    [ILGenerator] $Init

    Emitter($world, $code) {
        $this.Code = $code
        $this.World = $world
        $name = [AssemblyName]::new('PwshDT')
        $assembly = [AssemblyBuilder]::DefineDynamicAssembly($name, 'RunAndCollect')
        $this.Program = $assembly.DefineDynamicModule('Code').DefineType('Program', 'Public')
        $this.Init = $this.Program.DefineTypeInitializer().GetILGenerator()
    }

    [MethodBuilder] Method([type[]] $parameters) {
        $this.Serial++
        return $this.Program.DefineMethod("term$($this.Serial)", 'Public,Static', [object], $parameters)
    }

    # Referenced declarations form a DAG. Emit dependencies first so the
    # type initializer constructs each global value exactly once.
    [FieldBuilder] Global([Symbol] $sym) {
        if ($this.Globals[$sym]) { return $this.Globals[$sym] }
        $method = $this.Method(@())
        $il = $method.GetILGenerator()
        $this.Emit($il, $this.Code[$sym], @{})
        $il.Emit([OpCodes]::Ret)
        $field = $this.Program.DefineField($method.Name, [object], 'Private,Static,InitOnly')
        $this.Init.Emit([OpCodes]::Call, $method)
        $this.Init.Emit([OpCodes]::Stsfld, $field)
        $this.Globals[$sym] = $field
        return $field
    }

    # Captured slots start at zero. The current argument uses slot -1.
    # An empty environment uses a null target and allocates no array.
    [hashtable] Capture([ILGenerator] $il, $vars, $bodies) {
        $env = @{}
        $used = @(foreach ($var in $vars.Keys) {
            foreach ($expr in $bodies) {
                if ($expr.Contains($var)) {
                    $env[$var] = $env.Count
                    $var
                    break
                }
            }
        })
        if ($used.Length) { $this.Vector($il, $used, $vars) }
        else { $il.Emit([OpCodes]::Ldnull) }
        return $env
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

    [void] Emit([ILGenerator] $il, [Term] $term, [hashtable] $vars) {
        $parts = $term.Kids
        switch ($term.Kind) {
            Var {
                $i = $vars[$term]
                if ($null -eq $i) { throw "Missing local $term" }
                if ($i -is [LocalBuilder]) { $il.Emit([OpCodes]::Ldloc, $i) }
                elseif ($i -eq -1) { $il.Emit([OpCodes]::Ldarg_1) }
                else {
                    $il.Emit([OpCodes]::Ldarg_0)
                    $il.Emit([OpCodes]::Ldc_I4, $i)
                    $il.Emit([OpCodes]::Ldelem_Ref)
                }
            }
            Const { $il.Emit([OpCodes]::Ldsfld, $this.Global($term.Data)) }
            Erased { $il.Emit([OpCodes]::Ldnull) }
            Unreachable {
                $il.Emit([OpCodes]::Newobj, [InvalidOperationException].GetConstructor([type[]]@()))
                $il.Emit([OpCodes]::Throw)
            }
            Pack {
                $il.Emit([OpCodes]::Ldc_I4, [int]$term.Data.Tag)
                $il.Emit([OpCodes]::Ldstr, [string]$term.Data.Ref.Data.Name)
                $this.Vector($il, $parts, $vars)
                $il.Emit([OpCodes]::Newobj, [DtValue].GetConstructors()[0])
            }
            Lam {
                $fn = $this.Method(@([object[]], [object]))
                $body = $fn.GetILGenerator()
                $env = $this.Capture($il, $vars, $parts[1])
                $env[$term.Data] = -1
                $this.Emit($body, $parts[1], $env)
                $body.Emit([OpCodes]::Ret)
                $il.Emit([OpCodes]::Ldftn, $fn)
                $il.Emit([OpCodes]::Newobj, $this.Closure.GetConstructors()[0])
            }
            Let {
                $locals = $vars.Clone()
                $locals[$term.Data] = $il.DeclareLocal([object])
                $this.Emit($il, $parts[0], $vars)
                $il.Emit([OpCodes]::Stloc, $locals[$term.Data])
                $this.Emit($il, $parts[1], $locals)
            }
            App {
                $this.Emit($il, $parts[0], $vars)
                $il.Emit([OpCodes]::Castclass, $this.Closure)
                $this.Emit($il, $parts[1], $vars)
                $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
            }
            Elim {
                $method = $this.Method(@([object[]], [object]))
                $env = $this.Capture($il, $vars, ($parts | Select-Object -Skip 2))
                $this.Branches($method, $term, $env)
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
        $ctors = $this.World[$term.Data.Family].Constructors
        $labels = [Label[]]@(foreach ($ctor in $ctors) { $il.DefineLabel() })
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Castclass, [DtValue])
        $il.Emit([OpCodes]::Callvirt, [DtValue].GetProperty('Tag').GetMethod)
        $il.Emit([OpCodes]::Switch, $labels)
        $il.Emit([OpCodes]::Newobj, [InvalidOperationException].GetConstructor([type[]]@()))
        $il.Emit([OpCodes]::Throw)
        foreach ($info in $ctors) {
            $il.MarkLabel($labels[$info.Tag])
            $this.Emit($il, $term.Kids[2 + $info.Tag], $vars)
            for ($i = 0; $i -lt $info.Arity - $info.Offset; $i++) {
                $il.Emit([OpCodes]::Castclass, $this.Closure)
                $this.Field($il, $i)
                $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
            }
            if ($term.Data.Induct) {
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

function Invoke-Core($entries, $world, $code) {
    if (!$entries.Where({ $_ -is [Term] }, 'First').Count) { return $entries }
    $emitter = [Emitter]::new($world, $code)
    $outputs = foreach ($term in $entries) {
        if ($term -is [string]) { $term }
        else {
            $entry = $emitter.Method(@())
            $il = $entry.GetILGenerator()
            $emitter.Emit($il, $term, @{})
            $il.Emit([OpCodes]::Ret)
            $entry
        }
    }
    $emitter.Init.Emit([OpCodes]::Ret)
    $type = $emitter.Program.CreateType()
    foreach ($output in $outputs) {
        if ($output -is [string]) { $output }
        else { $type.GetMethod($output.Name).CreateDelegate([Func[object]]).Invoke() }
    }
}
