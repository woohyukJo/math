# Check the two-digit witness at every broad timing row.
# -CheckInputs regenerates the proposed initial heights with the C search.
[CmdletBinding()]
param(
    [ValidateRange(1, 3)][int] $Jobs = 3,
    [switch] $CheckInputs,
    [switch] $Status,
    [string] $Parts
)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $worker = '../notes/comparison/emit_witness.py'
    $out = '.lake/build/lib/lean/Classification/Native'
    if ($Status) {
        python -B $worker --status
        if ($LASTEXITCODE) { throw 'Cannot inspect witness checks' }
        return
    }
    if ($CheckInputs) {
        python -B $worker --check
        if ($LASTEXITCODE) { throw 'The generated boundary heights have changed' }
    }
    lake build +Classification.General.WideWitnessEval:dynlib +Classification.General.WideWitnessCover
    if ($LASTEXITCODE) { throw 'Witness definitions or soundness proof failed' }
    $arguments = @('--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A witness check failed' }
    if ($Parts) { return }

    lake env lean -o "$out/WideWitnessData.olean" Classification/Native/WideWitnessData.lean
    if ($LASTEXITCODE) { throw 'Witness aggregation failed' }
    $expected = @{
        'Classification.General.WideWitness.signed_mod' = $false
        'Classification.General.WideWitness.lower_prefix' = $false
        'Classification.General.WideWitness.next_phase' = $false
        'Classification.General.WideWitness.run_sound' = $false
        'Classification.General.WideWitness.GoodJob.phase_test' = $false
        'Classification.General.WideWitness.GoodJob.track_good' = $false
        'Classification.General.WideWitness.checked_layout' = $false
        'Classification.General.WideWitness.counts' = $false
        'Classification.General.WideWitness.good' = $false
        'Classification.Native.WideWitness.tested' = $true
        'Classification.Native.WideWitness.good' = $true
    }
    foreach ($index in 0..11) {
        $expected["Classification.Native.WideWitness.ok$index"] = $true
    }
    $audit = @('import Classification.Native.WideWitnessData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Witness axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected witness axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete witness axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
