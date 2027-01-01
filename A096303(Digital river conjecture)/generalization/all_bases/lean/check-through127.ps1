# The classification up to and including base 127. On a new checkout
# use -Refresh to assemble every prerequisite. This runs only the targets
# needed by the theorem and reuses verified native batches.
[CmdletBinding()]
param(
    [ValidateRange(1, 4)][int] $Jobs = 2,
    [switch] $Refresh
)
$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $out = '.lake/build/lib/lean/Classification/Native'
    if ($Refresh) {
        ./check-words.ps1 -Refresh -Jobs $Jobs
        ./check-centers.ps1 -Jobs ([Math]::Min(2, $Jobs))
    }
    foreach ($file in 'WordData','CenterData') {
        if (!(Test-Path -LiteralPath "$out/$file.olean")) {
            throw "Missing $file. Run check-through127.ps1 -Refresh to prepare the inputs."
        }
    }
    lake build +Classification.General.EarlyExit +Classification.ThroughTen
    if ($LASTEXITCODE) { throw 'Prerequisite build failed' }
    lake env lean -o "$out/Through127.olean" Classification/Native/Through127.lean
    if ($LASTEXITCODE) { throw 'Failed to combine the early-exit results' }
    $expected = @{
        'Classification.General.EarlyExit.assemble' = $false
        'Classification.General.EarlyExit.split_odd' = $false
        'Classification.throughTen' = $false
        'Classification.Native.Small.request' = $true
        'Classification.Native.Small.inputs' = $true
        'Classification.Native.Small.starts' = $true
        'Classification.Native.Small.meet_iff' = $true
        'Classification.Native.Small.exact_cycles' = $true
        'Classification.through127' = $true
        'Classification.meetThrough127' = $true
    }
    $audit = @('import Classification.Native.Through127')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Classification axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected classification axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete classification axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
