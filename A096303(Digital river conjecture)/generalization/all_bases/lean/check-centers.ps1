# Build the independent centered-interval audit. Use -CheckInputs to
# regenerate and compare candidate shifts, -Status to inspect progress.
[CmdletBinding()]
param(
    [ValidateRange(1, 2)][int] $Jobs = 2,
    [switch] $CheckInputs,
    [switch] $Status,
    [string] $Parts
)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $worker = '../notes/rivers/emit_centers.py'
    $out = '.lake/build/lib/lean/Classification/Native'
    if ($Status) {
        python -B $worker --status
        if ($LASTEXITCODE) { throw 'Cannot inspect centered checks' }
        return
    }
    if ($CheckInputs) {
        python -B $worker --check
        if ($LASTEXITCODE) { throw 'The generated shift parameters have changed' }
    }
    lake build +Classification.General.CenterEval:dynlib +Classification.General.CenterRequests
    if ($LASTEXITCODE) { throw 'Centered definitions or soundness proof failed' }
    $arguments = @('--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A centered check failed' }
    if ($Parts) { return }

    lake env lean -o "$out/CenterData.olean" Classification/Native/CenterData.lean
    if ($LASTEXITCODE) { throw 'Centered aggregation failed' }
    $expected = @{
        'Classification.General.Center.last_upper' = $false
        'Classification.General.Center.last_lower' = $false
        'Classification.General.Center.covers' = $false
        'Classification.General.Center.Safe.step' = $false
        'Classification.General.Center.Path.move' = $false
        'Classification.General.Center.Data.byClock' = $false
        'Classification.General.Center.sizes' = $false
        'Classification.General.Center.covered_keys' = $false
        'Classification.General.Center.byClock' = $false
        'Classification.Native.Center.tested' = $true
        'Classification.Native.Center.byClock' = $true
        'Classification.Native.Center.input' = $true
    }
    foreach ($index in 0..19) {
        $expected["Classification.Native.Center.ok$index"] = $true
    }
    $audit = @('import Classification.Native.CenterData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Centered axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected centered axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete centered axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
