# The classification through base 127 and common early exit through base 256.
# On a new checkout use -Refresh to prepare both families of certificates.
[CmdletBinding()]
param(
    [ValidateRange(1, 3)][int] $Jobs = 2,
    [switch] $Refresh
)
$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $out = '.lake/build/lib/lean/Classification/Native'
    if ($Refresh) {
        ./check-through127.ps1 -Refresh -Jobs $Jobs
        ./check-witness.ps1 -Jobs $Jobs
    }
    foreach ($file in 'Through127','WideWitnessData') {
        if (!(Test-Path -LiteralPath "$out/$file.olean")) {
            throw "Missing $file. Run check-early.ps1 -Refresh to prepare the inputs."
        }
    }
    lake build +Classification.General.PreReduce
    if ($LASTEXITCODE) { throw 'Pre-hold reduction failed to build' }
    lake env lean -o "$out/CommonExit.olean" Classification/Native/CommonExit.lean
    if ($LASTEXITCODE) { throw 'Failed to combine the early-exit results' }
    $expected = @{
        'Classification.General.WideReverse.bound' = $false
        'Classification.General.WideRecover.recover' = $false
        'Classification.General.WideTrack.early' = $false
        'Classification.General.Physical.Pre.launches' = $false
        'Classification.General.Physical.Pre.prepared' = $false
        'Classification.General.Physical.Pre.classify' = $false
        'Classification.through127' = $true
        'Classification.Native.early_on_all_rows' = $true
        'Classification.Native.all_launches' = $true
        'Classification.Native.from_pre_hold' = $true
    }
    $audit = @('import Classification.Native.CommonExit')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Classification axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected early-exit axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete early-exit axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
