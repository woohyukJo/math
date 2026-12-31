# Verify the order-seven seeds and the reduction to early exits.
# On a fresh checkout use -Refresh to build all preceding numerical inputs.
[CmdletBinding()]
param(
    [ValidateRange(1, 3)][int] $Jobs = 3,
    [switch] $Refresh,
    [switch] $Status,
    [string] $Parts
)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
$oldPath = $env:PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $worker = '../notes/comparison/run_blocks.py'
    $out = '.lake/build/lib/lean/Classification/Native'
    if ($Status) {
        python -B $worker --seeds --status
        if ($LASTEXITCODE) { throw 'Cannot inspect seed checks' }
        return
    }
    if (!$Parts) {
        if ($Refresh) { ./check-units.ps1 -Refresh -Jobs $Jobs }
        if (!(Test-Path -LiteralPath "$out/UnitData.olean")) {
            throw 'Run check-units.ps1 first, or use -Refresh'
        }
    }
    lake build +Classification.General.SeedLong:dynlib +Classification.General.SeedCover
    if ($LASTEXITCODE) { throw 'Seed definitions or soundness proof failed' }
    $arguments = @('--seeds', '--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A seed check failed' }
    if ($Parts) { return }

    $libs = @()
    if ($env:OS -eq 'Windows_NT') {
        $lib = (Resolve-Path -LiteralPath '.lake/build/lib/lean').Path
        $env:PATH = "$lib;$oldPath"
        foreach ($dep in 'PeakUpper','PeakMachine','PeakCheck','PeakSkipChain','PeakSkipRun',
                         'UnitEval','UnitInputs','SeedEval','SeedLong') {
            $libs += "--load-dynlib=$lib/Classification_General_$dep.dll"
        }
    }
    lake env lean @libs -o "$out/SeedLongCheck.olean" Classification/Native/SeedLongCheck.lean
    if ($LASTEXITCODE) { throw 'Base 127 cell chain or shifted suffix failed' }
    lake env lean -o "$out/SeedData.olean" Classification/Native/SeedData.lean
    if ($LASTEXITCODE) { throw 'Seed aggregation failed' }
    $expected = @{
        'Classification.General.SeedEval.Long.cell_exact' = $false
        'Classification.General.SeedEval.Long.long' = $false
        'Classification.General.SeedEval.reject' = $false
        'Classification.General.SeedEval.count' = $false
        'Classification.General.SeedEval.checked_rows' = $false
        'Classification.General.SeedEval.seed' = $false
        'Classification.Native.Seed.checked' = $true
        'Classification.Native.Seed.long127' = $true
        'Classification.Native.Seed.suffixes' = $true
        'Classification.Native.Post.seeds' = $true
        'Classification.Native.Post.wide_units' = $true
        'Classification.Native.Post.via_starts' = $true
    }
    foreach ($index in 0..2) {
        $expected["Classification.Native.Seed.ok$index"] = $true
    }
    $audit = @('import Classification.Native.SeedData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Seed axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected seed axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete seed axiom report' }
} finally {
    $env:PATH = $oldPath
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
