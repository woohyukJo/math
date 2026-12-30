# Rebuild the ordered certificates and audit the exact native dependencies.
[CmdletBinding()]
param([ValidateRange(1,3)][int] $Threads = 2)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = "$Threads"
    lake build Classification.Native.OrderedData
    if ($LASTEXITCODE) { throw 'Ordered certificate build failed' }
    $expected = @{
        'Classification.General.OrderedCharge.Batch.kernel_speed' = $false
        'Classification.General.OrderedCharge.Batch.combine' = $false
        'Classification.Native.OrderedCharge.largeJobs_verified' = $true
        'Classification.Native.OrderedCharge.large_speed' = $true
        'Classification.Native.OrderedCharge.covered' = $true
        'Classification.Native.OrderedCharge.covered_key' = $true
        'Classification.Native.OrderedCharge.from67' = $true
        'Classification.Native.OrderedCharge.row_speed' = $true
        'Classification.Native.OrderedCharge.reduction' = $true
    }
    $audit = @('import Classification.Native.OrderedData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Ordered axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected ordered axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete ordered axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
