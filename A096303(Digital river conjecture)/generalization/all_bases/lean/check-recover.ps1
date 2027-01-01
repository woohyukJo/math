# Carry recovery from the signed words and the 20 centered requests.
# -Refresh also checks the reverse graphs used at high orders.
[CmdletBinding()]
param(
    [ValidateRange(1, 4)][int] $Jobs = 2,
    [switch] $Status,
    [switch] $Refresh,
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
        python -B $worker --recover --status
        if ($LASTEXITCODE) { throw 'Cannot inspect recovery checks' }
        return
    }
    if (!$Parts -and ($Refresh -or !(Test-Path -LiteralPath "$out/RevBlockData.olean"))) {
        ./check-reverse.ps1 -Jobs $Jobs
    }
    lake build +Classification.General.RecoverEval:dynlib +Classification.General.RecoverLink
    if ($LASTEXITCODE) { throw 'Recovery definitions or soundness proof failed' }
    $arguments = @('--recover', '--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A short-order recovery check failed' }
    if ($Parts) { return }
    lake env lean -o "$out/RecoverData.olean" Classification/Native/RecoverData.lean
    if ($LASTEXITCODE) { throw 'Recovery aggregation failed' }

    $expected = @{
        'Classification.General.Recover.space' = $false
        'Classification.General.Recover.Run.process' = $false
        'Classification.General.Recover.Process.large' = $false
        'Classification.General.RecoverEval.trial_sound' = $false
        'Classification.General.RecoverEval.small_order' = $false
        'Classification.General.RecoverEval.combine' = $false
        'Classification.General.RecoverEval.counts' = $false
        'Classification.General.RecoverEval.centers' = $false
        'Classification.General.RecoverEval.partition' = $false
        'Classification.General.RecoverEval.signed' = $false
        'Classification.General.RecoverEval.centered' = $false
        'Classification.Native.Recover.verified' = $true
        'Classification.Native.Recover.signed' = $true
        'Classification.Native.Recover.centered' = $true
    }
    foreach ($index in 0..15) {
        $expected[('Classification.Native.Recover.ok{0:d2}' -f $index)] = $true
    }
    $audit = @('import Classification.Native.RecoverData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Recovery axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected recovery axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete recovery axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
