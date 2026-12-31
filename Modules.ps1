function Get-ContentHash([byte[]] $bytes) {
    [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($bytes))
}

# A compiler change invalidates checked module caches.
$compilerHash = Get-ContentHash ([Text.Encoding]::UTF8.GetBytes((
    [IO.Directory]::GetFiles($PSScriptRoot, '*.ps*1') | Sort-Object | ForEach-Object { [IO.File]::ReadAllText($_) }
) -join "`n"))

function New-Units($paths, $execute = $false, $libraries = @()) {
    @{
        Paths = @($paths | ForEach-Object { (Resolve-Path -LiteralPath $_).ProviderPath }) + (Get-Location).ProviderPath
        Execute = $execute
        # Host tactics can inspect and mutate Core objects.
        Cache = !$libraries.Count
        Loaded = [hashtable]::new([StringComparer]::Ordinal)
        Dependencies = [ordered]@{}
    }
}

# Read the proof resource without loading executable code.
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
        $file = if ([IO.Directory]::Exists($path)) { [IO.Path]::Combine($path, "$name.dt") }
                elseif ([IO.Path]::GetExtension($path) -ceq '.dt' -and [IO.Path]::GetFileNameWithoutExtension($path) -ceq $name) { $path }
        if ($file -and [IO.File]::Exists($file)) { return $file }
    }
    throw "Unknown module $name"
}

function Read-Source($file) {
    $errors = $tokens = $null
    $ast = [Management.Automation.Language.Parser]::ParseFile($file, [ref]$tokens, [ref]$errors)
    if ($errors.Count) { throw "Invalid source ${file}: $($errors[0].Message)" }
    $ast.GetScriptBlock()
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

function Import-Unit($name, $destination) {
    Assert-Name $name
    $unit = $units.Loaded[$name]
    if (!$unit) {
        $unit = @{ Busy = $true; Hash = $compilerHash; Refs = [hashtable]::new([StringComparer]::Ordinal) }
        $units.Loaded.Add($name, $unit)
        if ($name -cin 'Logic','Prelude','WellFounded') {
            $checked = Get-Builtin $name
            $unit.Refs = $checked.Refs
            $unit.World = $checked.World
        } else { Read-SourceUnit (Find-Unit $name) $unit }
        $unit.Busy = $false
    }
    if ($unit.Busy) { throw "Cyclic import $name" }
    $units.Dependencies[$name] = $unit.Hash
    foreach ($entry in $unit.World.GetEnumerator()) {
        if (!$world.Contains($entry.Key)) { $world.Add($entry.Key, $entry.Value) }
    }
    foreach ($key in $unit.Refs.psbase.Keys) {
        $ref = $unit.Refs[$key]
        if ($destination[$key] -eq $ref) { continue }
        if ($destination[$key]) { throw "Module name conflict $key" }
        $destination.Add($key, $ref)
    }
}

function Read-SourceUnit($file, $unit) {
    $world = [ordered]@{}
    $refs = $unit.Refs
    $exports = [hashtable]::new([StringComparer]::Ordinal)
    $units = $units.Clone()
    $units.Paths = @([IO.Path]::GetDirectoryName($file)) + $units.Paths
    $units.Dependencies = [ordered]@{}
    $sourceHash = Get-ContentHash ([IO.File]::ReadAllBytes($file))
    $cache = [IO.Path]::ChangeExtension($file, '.dtc')
    $fresh = $false
    if ($units.Cache -and [IO.File]::Exists($cache)) {
        $reader = [IO.BinaryReader]::new([IO.File]::OpenRead($cache))
        try {
            if ($reader.ReadString() -ceq 'PwshDT/Core/1' -and $reader.ReadString() -ceq $compilerHash -and
                $reader.ReadString() -ceq $sourceHash) {
                $fresh = $true
                $count = $reader.ReadUInt16()
                for ($i = 0; $i -lt $count; $i++) {
                    $dependency = Read-Identifier
                    $hash = $reader.ReadString()
                    Import-Unit $dependency $refs
                    if ($units.Loaded[$dependency].Hash -cne $hash) { $fresh = $false }
                }
                if ($fresh) { Read-ModuleBody $refs }
            }
        } finally { $reader.Dispose() }
    }
    if (!$fresh) {
        $null = Read-Program (Read-Source $file) $world $refs Module
        if ($units.Cache) {
            $writer = [IO.BinaryWriter]::new([IO.MemoryStream]::new())
            try {
                $writer.Write('PwshDT/Core/1')
                $writer.Write($compilerHash)
                $writer.Write($sourceHash)
                $writer.Write([uint16]$units.Dependencies.Count)
                $inherited = @{}
                foreach ($key in $units.Dependencies.Keys) {
                    $writer.Write([string]$key)
                    $writer.Write([string]$units.Loaded[$key].Hash)
                    foreach ($symbol in $units.Loaded[$key].World.Keys) { $inherited[$symbol] = $true }
                }
                Write-ModuleBody @($world.Keys.Where({ $_ -eq $_.Origin -and !$inherited[$_] })) $exports
                [IO.File]::WriteAllBytes($cache, $writer.BaseStream.ToArray())
            } finally { $writer.Dispose() }
        }
    }
    $unit.World = $world
    $fingerprint = (
        $units.Dependencies.GetEnumerator() | ForEach-Object { "$($_.Key):$($_.Value)" }
    ) -join "`n"
    $unit.Hash = Get-ContentHash ([Text.Encoding]::UTF8.GetBytes($compilerHash + $sourceHash + $fingerprint))
}

function Write-ModuleBody($symbols, $exports) {
    Write-Declarations $symbols
    $writer.Write([uint16]$exports.psbase.Count)
    foreach ($key in $exports.psbase.Keys) {
        $writer.Write([string]$key)
        $writer.Write([string]$exports[$key])
    }
}

function Read-ModuleBody($refs) {
    $scope = $definitions = @{}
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
}

# Proof resources are read as data. They contain all user declarations.
function Read-Unit($refs) {
    if ($reader.ReadString() -cne 'PwshDT/3') { throw 'Unsupported proof format' }
    $null = Read-Identifier
    $count = $reader.ReadUInt16()
    for ($i = 0; $i -lt $count; $i++) {
        $builtin = Read-Identifier
        if ($builtin -cnotin 'Logic','Prelude','WellFounded') { throw 'Expected a built-in library' }
        Import-Unit $builtin $refs
    }
    Read-ModuleBody $refs
}

function Export-DTModule {
    param(
        [Parameter(Mandatory)] [string] $Name,
        [Parameter(Mandatory)] [string] $Path,
        [Parameter(Mandatory)] [object] $Program,
        [string[]] $ModulePath = @(),
        [Alias('Tactics')] [hashtable[]] $Libraries = @()
    )
    Assert-Name $Name
    $world = [ordered]@{}
    $units = New-Units $ModulePath $true $Libraries
    if ($Program -isnot [scriptblock]) {
        $file = (Resolve-Path -LiteralPath $Program).ProviderPath
        $units.Paths = @([IO.Path]::GetDirectoryName($file)) + $units.Paths
        $Program = Read-Source $file
    }
    $computed = @{}
    $tactics = New-Registry $Libraries
    $entries = Read-Program $Program $world
    $writer = [IO.BinaryWriter]::new([IO.MemoryStream]::new())
    try {
        $writer.Write('PwshDT/3')
        $writer.Write($Name)
        $builtinNames = @($units.Loaded.psbase.Keys.Where({ $_ -cin 'Logic','Prelude','WellFounded' }))
        $writer.Write([uint16]$builtinNames.Count)
        $inherited = @{}
        foreach ($key in $builtinNames) {
            $writer.Write([string]$key)
            foreach ($symbol in $units.Loaded[$key].World.Keys) { $inherited[$symbol] = $true }
        }
        Write-ModuleBody @($world.Keys.Where({ $_ -eq $_.Origin -and !$inherited[$_] -and !$world[$_]['Private'] })) @{}
        $full = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Path)
        Save-CoreModule $world $entries $Name ($writer.BaseStream.ToArray()) $full
        $full
    } finally { $writer.Dispose() }
}
