# Optional native-only arithmetic audit. The general kernel audit does not
# import Classification.Native. Use -Status to inspect a running batch.
[CmdletBinding()]
param(
    [ValidateRange(1, 7)][int] $Jobs = 4,
    [ValidateRange(1, 128)][int] $ReserveGiB = 8,
    [switch] $Resume,
    [switch] $Status,
    [string] $Parts
)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '1'
    $worker = '../notes/rivers/run_peaks.py'
    if ($Status) {
        uv run --offline python -B $worker --status
        if ($LASTEXITCODE) { throw 'Reading peak status failed' }
        return
    }

    uv run --offline python -B ../notes/rivers/emit_peaks.py --check
    if ($LASTEXITCODE) { throw 'Regenerate peak inputs with emit_peaks.py' }

    # Keep the compiled evaluator independent of the obstruction database.
    # Only the aggregate proof needs GroupTiming and the related proofs.
    lake build +Classification.General.PeakPayload:dynlib +Classification.General.PeakBatch
    if ($LASTEXITCODE) { throw 'Peak definitions or correspondence proof failed' }

    $arguments = @('--jobs', "$Jobs", '--reserve', "$ReserveGiB")
    if ($Resume) { $arguments += '--resume' }
    if ($Parts) { $arguments += @('--parts', $Parts) }
    uv run --offline python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A native peak check failed' }
    if ($Parts) { return }

    $out = '.lake/build/lib/lean/Classification/Native/PeakData.olean'
    lake env lean -o $out Classification/Native/PeakData.lean
    if ($LASTEXITCODE) { throw 'Native peak aggregate failed' }
    $expected = @{
        'Classification.General.PeakBatch.roster' = $false
        'Classification.General.PeakBatch.roster_counts' = $false
        'Classification.General.PeakBatch.all_peaks_of_checked' = $false
        'Classification.General.PeakBatch.peaks_by_key' = $false
        'Classification.Native.Peak.checked' = $true
        'Classification.Native.Peak.all_peaks' = $true
        'Classification.Native.Peak.covered_key' = $true
    }
    $audit = @('import Classification.Native.PeakData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Peak axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected peak axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete peak axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
