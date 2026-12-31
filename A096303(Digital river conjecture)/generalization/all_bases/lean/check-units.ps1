# Four-digit window audit, including the reduction to one seed per group.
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
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $worker = '../notes/comparison/run_blocks.py'
    $out = '.lake/build/lib/lean/Classification/Native'
    if ($Status) {
        python -B $worker --units --status
        if ($LASTEXITCODE) { throw 'Cannot inspect window checks' }
        return
    }
    if (!$Parts) {
        if ($Refresh) { ./check-blocks.ps1 -Refresh -Jobs $Jobs }
        if (!(Test-Path -LiteralPath "$out/BlockPost.olean")) {
            throw 'Run check-blocks.ps1 first, or use -Refresh'
        }
    }
    lake build +Classification.General.UnitEval:dynlib +Classification.General.SeedCriterion
    if ($LASTEXITCODE) { throw 'Window definitions or soundness proof failed' }
    $arguments = @('--units', '--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A window check failed' }
    if ($Parts) { return }

    lake env lean -o "$out/UnitData.olean" Classification/Native/UnitData.lean
    if ($LASTEXITCODE) { throw 'Window aggregation failed' }
    $expected = @{
        'Classification.General.UnitEval.count' = $false
        'Classification.General.UnitEval.covers' = $false
        'Classification.General.UnitEval.result' = $false
        'Classification.General.UnitEval.short' = $false
        'Classification.General.Physical.Post.meet_of_seeds' = $false
        'Classification.Native.UnitWord.checked' = $true
        'Classification.Native.Post.windows' = $true
        'Classification.Native.Post.transfer7' = $true
        'Classification.Native.Post.via_seeds' = $true
    }
    foreach ($index in 0..2) {
        $expected["Classification.Native.UnitWord.ok$index"] = $true
    }
    $audit = @('import Classification.Native.UnitData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Window axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected window axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete window axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
