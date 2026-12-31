function New-Units($paths, $execute = $false, $libraries = @()) {
    @{
        Paths = @($paths | ForEach-Object { (Resolve-Path -LiteralPath $_).ProviderPath })
        Execute = $execute
        # Host tactics can inspect and mutate Core objects.
        Cache = !$libraries.Count
        Loaded = [hashtable]::new([StringComparer]::Ordinal)
    }
}

# Only inspect the managed resource directory. The caller decides whether
# to link executable code after the declarations have passed admission.
function Open-Resource([byte[]] $image) {
    $pe = [PEReader]::new([IO.MemoryStream]::new($image))
    try {
        $md = [PEReaderExtensions]::GetMetadataReader($pe)
        $dir = $pe.PEHeaders.CorHeader.ResourcesDirectory
        foreach ($handle in $md.ManifestResources) {
            $entry = $md.GetManifestResource($handle)
            if ($md.GetString($entry.Name) -cne 'PwshDT' -or !$entry.Implementation.IsNil) { continue }
            $data = $pe.GetSectionData($dir.RelativeVirtualAddress).GetReader($entry.Offset, ($dir.Size - $entry.Offset))
            $bytes = $data.ReadBytes($data.ReadInt32())
            return [IO.BinaryReader]::new([IO.MemoryStream]::new($bytes), [Text.UTF8Encoding]::new($false, $true))
        }
        throw 'Missing PwshDT resource'
    } finally { $pe.Dispose() }
}

function Find-Unit($name) {
    foreach ($path in $units.Paths) {
        $file = if ([IO.Directory]::Exists($path)) { [IO.Path]::Combine($path, "$name.dll") }
                elseif ([IO.Path]::GetFileNameWithoutExtension($path) -ceq $name) { $path }
        if ($file -and [IO.File]::Exists($file)) { return $file }
    }
    throw "Unknown module $name"
}

# Check a built-in library in isolation. Only its closed declarations
# are shared. Specializations and user definitions stay in the caller.
$builtins = @{}
function Get-Builtin($name) {
    if ($units.Cache -and $builtins[$name]) { return $builtins[$name] }
    $library = switch ($name) { Logic { $logic } Prelude { $prelude } WellFounded { $wellFounded } }
    $world = [ordered]@{}
    $refs = [hashtable]::new([StringComparer]::Ordinal)
    $null = Read-Program $library $world $refs Library
    if ($name -ceq 'Logic') {
        foreach ($key in @($refs.psbase.Keys)) {
            if ($key -cin $logicExports) { continue }
            $world[$refs[$key].Data].Private = $true
            $refs.Remove($key)
        }
    }
    $checked = @{ World = $world; Refs = $refs }
    if ($units.Cache) { $builtins[$name] = $checked }
    $checked
}

function Import-Unit($name, $destination, $expected = $null, $file = $null) {
    if (!$file) { Assert-Name $name }
    $unit = $units.Loaded[$name]
    if ($unit) {
        if ($unit.Busy) { throw "Cyclic import $name" }
        if ($null -ne $expected -and $unit.Hash -cne $expected) { throw "Changed dependency $name" }
    } else {
        $unit = @{ Busy = $true; Hash = ''; Refs = [hashtable]::new([StringComparer]::Ordinal) }
        $units.Loaded.Add($name, $unit)
        if ($name -cin 'Logic','Prelude','WellFounded' -and !$file) {
            if ($expected) { throw "Expected a built-in library $name" }
            $checked = Get-Builtin $name
            $unit.Refs = $checked.Refs
            foreach ($entry in $checked.World.GetEnumerator()) { $world.Add($entry.Key, $entry.Value) }
        } else {
            $file ??= Find-Unit $name
            $image = [IO.File]::ReadAllBytes($file)
            $unit.Hash = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($image))
            if ($null -ne $expected -and $unit.Hash -cne $expected) { throw "Changed dependency $name" }
            $reader = Open-Resource $image
            try { Read-Unit $unit.Refs } finally { $reader.Dispose() }
        }
        $unit.Busy = $false
    }
    foreach ($key in $unit.Refs.psbase.Keys) {
        $ref = $unit.Refs[$key]
        if ($destination[$key] -eq $ref) { continue }
        if ($destination[$key]) { throw "Module name conflict $key" }
        $destination.Add($key, $ref)
    }
}

function Read-Unit($refs) {
    if ($reader.ReadString() -cne 'PwshDT/1') { throw 'Unsupported module format' }
    $id = Read-Identifier
    if ($name -and $id -cne $name) { throw "Expected module $name, got $id" }
    $count = $reader.ReadUInt16()
    for ($i = 0; $i -lt $count; $i++) {
        Import-Unit (Read-Identifier) $refs ($reader.ReadString())
    }
    $scope = $definitions = @{}
    $inherited = $refs.Clone()
    Read-Declarations
    $count = $reader.ReadUInt16()
    for ($i = 0; $i -lt $count; $i++) {
        $key = Read-Identifier
        $text = $reader.ReadString()
        if (!$units.Execute) { continue }
        $errors = $tokens = $null
        $ast = [Management.Automation.Language.Parser]::ParseInput($text, [ref]$tokens, [ref]$errors)
        if ($errors.Count) { throw "Invalid tactic $key" }
        Add-Tactic $key (Read-Quotation $ast $refs)
    }
    if ($reader.BaseStream.Position -ne $reader.BaseStream.Length) { throw 'Trailing module data' }
    if ($units.Execute) {
        # Unload requests collection once the last field or delegate dies.
        $context = [Runtime.Loader.AssemblyLoadContext]::new($id, $true)
        try { $type = $context.LoadFromStream([IO.MemoryStream]::new($image)).GetType('Program', $true) }
        finally { $context.Unload() }
        Initialize-Program $type $world
        foreach ($key in $refs.psbase.Keys) {
            if ($inherited[$key]) { continue }
            $field = $type.GetField("out.$key")
            if ($field) { $world[$refs[$key].Data].Runtime = $field }
        }
    }
}

function Export-DTModule {
    param(
        [Parameter(Mandatory)] [string] $Name,
        [Parameter(Mandatory)] [string] $Path,
        [Parameter(Mandatory)] [scriptblock] $Program,
        [string[]] $ModulePath = @(),
        [Alias('Tactics')] [hashtable[]] $Libraries = @()
    )
    Assert-Name $Name
    if ($Name -cin 'Logic','Prelude','WellFounded') { throw "Reserved module $Name" }
    $world = [ordered]@{}
    $units = New-Units $ModulePath $true $Libraries
    $computed = @{}
    $tactics = New-Registry $Libraries
    $exports = [hashtable]::new([StringComparer]::Ordinal)
    foreach ($key in $tactics.psbase.Keys) {
        $value = $tactics[$key]
        if ($value -is [scriptblock]) { continue }
        if ($value -isnot [Tactic] -or !$value.Source) { throw "Cannot persist captured tactic $key" }
        $exports.Add($key, $value.Source)
    }
    $null = Read-Program $Program $world -mode Module
    $writer = [IO.BinaryWriter]::new([IO.MemoryStream]::new())
    $writer.Write('PwshDT/1')
    $writer.Write($Name)
    $writer.Write([uint16]$units.Loaded.psbase.Count)
    $imports = @{}
    foreach ($key in $units.Loaded.psbase.Keys) {
        if ($key -ceq $Name) { throw "Cyclic import $Name" }
        $unit = $units.Loaded[$key]
        $writer.Write([string]$key)
        $writer.Write([string]$unit.Hash)
        foreach ($ref in $unit.Refs.psbase.Values) { $imports[$ref.Data] = $true }
    }
    $symbols = @($world.Keys.Where({ $_ -eq $_.Origin -and !$imports[$_] -and !$world[$_]['Private'] }))
    Write-Declarations $symbols
    $writer.Write([uint16]$exports.psbase.Count)
    foreach ($key in $exports.psbase.Keys) {
        $writer.Write([string]$key)
        $writer.Write($exports[$key])
    }
    $full = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Path)
    Save-CoreModule $world $symbols $Name ($writer.BaseStream.ToArray()) $full
    $full
}
