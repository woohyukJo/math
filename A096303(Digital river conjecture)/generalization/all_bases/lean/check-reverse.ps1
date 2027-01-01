# Reverse graph checks for both ranges of high carries.
# This audit is independent of the native forward and final-cell batches.
[CmdletBinding()]
param(
    [ValidateRange(1, 4)][int] $Jobs = 2,
    [switch] $Status,
    [string] $Parts
)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
$oldPath = $env:PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $worker = '../notes/comparison/run_blocks.py'
    $out = '.lake/build/lib/lean/Classification/Native'
    if ($Status) {
        python -B $worker --reverse --status
        if ($LASTEXITCODE) { throw 'Cannot inspect reverse checks' }
        return
    }
    lake build +Classification.General.RevBlockEval:dynlib +Classification.General.RevBlockLink
    if ($LASTEXITCODE) { throw 'Reverse definitions or soundness proof failed' }
    $arguments = @('--reverse', '--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A reverse graph check failed' }
    if ($Parts) { return }

    $libs = @()
    if ($env:OS -eq 'Windows_NT') {
        $lib = (Resolve-Path -LiteralPath '.lake/build/lib/lean').Path
        $env:PATH = "$lib;$oldPath"
        foreach ($dep in 'BlockEval','BlockSearch','Mass','MassGrid','RevBlockEval') {
            $libs += "--load-dynlib=$lib/Classification_General_$dep.dll"
        }
    }
    lake env lean @libs -o "$out/RevBlockData.olean" Classification/Native/RevBlockData.lean
    if ($LASTEXITCODE) { throw 'Reverse aggregation failed' }

    $expected = @{
        'Classification.General.RevBlock.prefix_bound' = $false
        'Classification.General.RevBlock.Graph.estimate' = $false
        'Classification.General.RevBlock.Eval.finite_graph' = $false
        'Classification.General.RevBlock.Eval.checked' = $false
        'Classification.General.RevBlock.Eval.counts' = $false
        'Classification.General.RevBlock.Eval.fixed_ok' = $false
        'Classification.General.RevBlock.Eval.split_ok' = $false
        'Classification.General.RevBlock.Eval.center_ok' = $false
        'Classification.General.RevBlock.Eval.signed' = $false
        'Classification.General.RevBlock.Eval.centered' = $false
        'Classification.Native.RevBlock.tables_ok' = $true
        'Classification.Native.RevBlock.validated' = $true
        'Classification.Native.RevBlock.signed' = $true
        'Classification.Native.RevBlock.centered' = $true
    }
    foreach ($index in 0..7) {
        $expected["Classification.Native.RevBlock.ok$index"] = $true
    }
    $audit = @('import Classification.Native.RevBlockData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Reverse axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected reverse axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete reverse axiom report' }
} finally {
    $env:PATH = $oldPath
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
