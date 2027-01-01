# Check the conditional all-base assembly and its native dependency boundary.
# With -Refresh, regenerate the finite input aggregates as well.
[CmdletBinding()]
param(
    [ValidateRange(1,3)][int] $Jobs = 2,
    [switch] $Refresh
)
$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = "$Jobs"
    ./check-prehold.ps1 -Jobs $Jobs -Refresh:$Refresh
    lake build +Classification.General.RadixRemaining +Classification.General.RadixCrossScale
    if ($LASTEXITCODE) { throw 'Large-base comparison modules failed' }
    $out = '.lake/build/lib/lean/Classification/Native/FromLarge.olean'
    lake env lean -o $out Classification/Native/FromLarge.lean
    if ($LASTEXITCODE) { throw 'All-base assembly failed' }
    $expected = @{
        'Classification.General.Radix.change_drift' = $false
        'Classification.General.Radix.PerOrbit.classify' = $false
        'Classification.General.Radix.BaseInputs.classify' = $false
        'Classification.General.Radix.Crossing.example_family' = $false
        'Classification.through256' = $true
        'Classification.exactOfLarge' = $true
        'Classification.meetOfRemaining' = $true
    }
    $audit = @('import Classification.Native.FromLarge', 'import Classification.General.RadixCrossScale')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'All-base axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected all-base axiom entry $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete all-base axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
