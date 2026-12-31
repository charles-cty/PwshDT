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
    [ILGenerator] $Init

    Emitter($world) {
        $this.World = $world
        $name = [AssemblyName]::new('PwshDT')
        $assembly = [AssemblyBuilder]::DefineDynamicAssembly($name, 'RunAndCollect')
        $this.Program = $assembly.DefineDynamicModule('Code').DefineType('Program', 'Public')
        $this.Init = $this.Program.DefineTypeInitializer().GetILGenerator()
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
        }
        if ($caller -and $term.Kind -eq 'Elim') {
            $this.Branches($method, $term, $frame)
        } else {
            if ($caller) {
                $frame.Locals[$term.Data] = -1
                $term = $term.Kids[1]
            }
            $this.Emit($frame, $term)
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
        if ($decl.Kind -eq 'Ctor') {
            $binders = (Get-Telescope $decl.Type).Binders
            $fields = @(for ($i = 0; $i -lt $decl.Fields.Length; $i++) {
                if ($decl.Fields[$i] -ge 0) { $binders[$decl.Offset + $i].Variable }
            })
            $body = New-Abstraction Lam $binders (New-Node Pack $decl $fields)
            $method = $this.Compile($body, @{}, $null)
        } else { $method = $this.Compile($decl.Body, $decl.Erase, $null) }
        $field = $this.Program.DefineField($method.Name, [object], 'Private,Static,InitOnly')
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
        $il = $frame.IL
        $layout = $frame.Erase[$term]
        if ($layout -is [bool]) {
            $il.Emit([OpCodes]::Ldnull)
            return
        }
        $parts = $term.Kids
        switch ($term.Kind) {
            Var {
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
            Const { $il.Emit([OpCodes]::Ldsfld, $this.Global($term.Data)) }
            Pack {
                $il.Emit([OpCodes]::Ldc_I4, [int]$term.Data.Tag)
                $il.Emit([OpCodes]::Ldstr, [string]$term.Data.Ref.Data.Name)
                $this.Vector($frame, $parts)
                $il.Emit([OpCodes]::Newobj, [DtValue].GetConstructors()[0])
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
                $this.Emit($frame, $parts[1])
            }
            App {
                $this.Emit($frame, $parts[0])
                $il.Emit([OpCodes]::Castclass, $this.Closure)
                $this.Emit($frame, $parts[1])
                $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
            }
            Elim {
                $family = $this.World[$term.Data.Family]
                if ($family.Sort) {
                    $method = $this.Compile($term, $frame.Erase, $frame)
                    $this.Emit($frame, $parts[0])
                    $il.Emit([OpCodes]::Call, $method)
                } elseif ($family.Singleton -and !$family.Constructors[0].Recursive.Length) {
                    $this.Emit($frame, $parts[2])
                    foreach ($arg in $layout) {
                        $il.Emit([OpCodes]::Castclass, $this.Closure)
                        if ($arg) { $this.Emit($frame, $arg) }
                        else { $il.Emit([OpCodes]::Ldnull) }
                        $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
                    }
                } else {
                    # An empty family or one recursive constructor has no finite proof.
                    $this.Unreachable($il)
                }
            }
            default { throw "Cannot lower $($term.Kind)" }
        }
    }

    [void] Unreachable([ILGenerator] $il) {
        $il.Emit([OpCodes]::Newobj, [InvalidOperationException].GetConstructor([type[]]@()))
        $il.Emit([OpCodes]::Throw)
    }

    [void] Field([ILGenerator] $il, [int] $index) {
        if ($index -lt 0) {
            $il.Emit([OpCodes]::Ldnull)
            return
        }
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Castclass, [DtValue])
        $il.Emit([OpCodes]::Callvirt, [DtValue].GetProperty('Fields').GetMethod)
        $il.Emit([OpCodes]::Ldc_I4, $index)
        $il.Emit([OpCodes]::Ldelem_Ref)
    }

    [void] Branches([MethodBuilder] $method, $term, $frame) {
        $il = $frame.IL
        $ctors = $this.World[$term.Data.Family].Constructors
        $labels = [Label[]]@(foreach ($ctor in $ctors) { $il.DefineLabel() })
        $il.Emit([OpCodes]::Ldarg_1)
        $il.Emit([OpCodes]::Castclass, [DtValue])
        $il.Emit([OpCodes]::Callvirt, [DtValue].GetProperty('Tag').GetMethod)
        $il.Emit([OpCodes]::Switch, $labels)
        $this.Unreachable($il)
        foreach ($info in $ctors) {
            $il.MarkLabel($labels[$info.Tag])
            $this.Emit($frame, $term.Kids[2 + $info.Tag])
            foreach ($slot in $info.Fields) {
                $il.Emit([OpCodes]::Castclass, $this.Closure)
                $this.Field($il, $slot)
                $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
            }
            if ($term.Data.Induct) {
                foreach ($i in $info.Recursive) {
                    $il.Emit([OpCodes]::Castclass, $this.Closure)
                    $il.Emit([OpCodes]::Ldarg_0)
                    $this.Field($il, $info.Fields[$i])
                    $il.Emit([OpCodes]::Call, $method)
                    $il.Emit([OpCodes]::Callvirt, $this.Closure.GetMethod('Invoke'))
                }
            }
            $il.Emit([OpCodes]::Ret)
        }
    }
}

function Invoke-Core($entries, $world) {
    if (!$entries.Where({ $_ -isnot [string] }, 'First').Count) { return $entries }
    $emitter = [Emitter]::new($world)
    $outputs = foreach ($entry in $entries) {
        if ($entry -is [string]) { $entry }
        else { $emitter.Compile($entry.Term, $entry.Erase, $null) }
    }
    $emitter.Init.Emit([OpCodes]::Ret)
    $type = $emitter.Program.CreateType()
    foreach ($output in $outputs) {
        if ($output -is [string]) { $output }
        else { $type.GetMethod($output.Name).CreateDelegate([Func[object]]).Invoke() }
    }
}
