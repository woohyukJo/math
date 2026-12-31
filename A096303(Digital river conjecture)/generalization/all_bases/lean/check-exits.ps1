# Terminal comparison for the signed groups. Earlier cells remain hypotheses.
# On a fresh checkout use -Refresh to build all preceding numerical inputs.
[CmdletBinding()]
param(
    [ValidateRange(1, 4)][int] $Jobs = 3,
    [switch] $Refresh,
    [switch] $Status,
    [string] $Parts
)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $worker = '../notes/comparison/run_blocks.py'
    $out = '.lake/build/lib/lean/Classification/Native'
    if ($Status) {
        python -B $worker --terminals --status
        if ($LASTEXITCODE) { throw 'Cannot inspect terminal checks' }
        return
    }
    if (!$Parts) {
        if ($Refresh) { ./check-seeds.ps1 -Refresh -Jobs ([Math]::Min(3, $Jobs)) }
        if (!(Test-Path -LiteralPath "$out/SeedData.olean")) {
            throw 'Run check-seeds.ps1 first, or use -Refresh'
        }
    }
    lake build +Classification.General.ExitTable:dynlib +Classification.General.ExitCriterion +Classification.General.ExitPartition
    if ($LASTEXITCODE) { throw 'Terminal definitions or soundness proof failed' }
    $arguments = @('--terminals', '--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A terminal check failed' }
    if ($Parts) { return }

    lake env lean -o "$out/ExitData.olean" Classification/Native/ExitData.lean
    if ($LASTEXITCODE) { throw 'Terminal aggregation failed' }
    $expected = @{
        'Classification.General.ExitEval.impossible' = $false
        'Classification.General.ExitEval.finish' = $false
        'Classification.General.ExitEval.Prefix.early' = $false
        'Classification.General.ExitEval.sizes' = $false
        'Classification.General.ExitEval.Inputs.starts' = $false
        'Classification.Native.Exit.tested' = $true
        'Classification.General.ExitEval.keys' = $false
        'Classification.General.ExitEval.partition_ok' = $false
        'Classification.Native.Exit.starts' = $true
        'Classification.Native.Exit.via_prefixes' = $true
        'Classification.Native.Exit.exact_cycles' = $true
    }
    foreach ($index in 0..7) {
        $expected["Classification.Native.Exit.ok$index"] = $true
    }
    $audit = @('import Classification.Native.ExitData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Terminal axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected terminal axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete terminal axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
