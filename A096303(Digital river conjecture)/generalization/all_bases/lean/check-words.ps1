# Verify all three signed cells, their translations and the signed early exits.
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
        python -B $worker --words --status
        if ($LASTEXITCODE) { throw 'Cannot inspect signed word checks' }
        return
    }
    if (!$Parts) {
        if ($Refresh) {
            ./check-exits.ps1 -Refresh -Jobs $Jobs
            ./check-recover.ps1 -Refresh -Jobs $Jobs
        }
        if (!(Test-Path -LiteralPath "$out/ExitData.olean") -or !(Test-Path -LiteralPath "$out/RecoverData.olean")) {
            throw 'Run check-exits.ps1 and check-recover.ps1 first, or use -Refresh'
        }
    }
    lake build +Classification.General.WordFast:dynlib +Classification.General.ExitInputs +Classification.General.WordPrefix
    if ($LASTEXITCODE) { throw 'Signed word definitions or soundness proof failed' }
    $arguments = @('--words', '--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A signed word check failed' }
    if ($Parts) { return }

    lake env lean -o "$out/WordData.olean" Classification/Native/WordData.lean
    if ($LASTEXITCODE) { throw 'Signed word aggregation failed' }
    $expected = @{
        'Classification.General.LowerWord.Fast.check_eq' = $false
        'Classification.General.LowerWord.make_step' = $false
        'Classification.General.LowerWord.Chain.shift' = $false
        'Classification.General.LowerWord.route' = $false
        'Classification.General.LowerWord.repair' = $false
        'Classification.General.LowerWord.prefix_ok' = $false
        'Classification.Native.Word.arithmetic' = $true
        'Classification.Native.Word.verified' = $true
        'Classification.Native.Word.input' = $true
        'Classification.Native.Word.byClock' = $true
    }
    foreach ($index in 0..7) {
        $expected["Classification.Native.Word.ok$index"] = $true
    }
    $audit = @('import Classification.Native.WordData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Signed word axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected signed word axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete signed word axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
