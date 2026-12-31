# Last speed rows and their integration with the ordinary entrance rule.
# On a fresh checkout use -Refresh to include the two older audits.
[CmdletBinding()]
param(
    [ValidateRange(1, 4)][int] $Jobs = 3,
    [switch] $Refresh,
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
    if ($Status) {
        python -B $worker --status
        if ($LASTEXITCODE) { throw 'Cannot inspect graph checks' }
        return
    }
    if (!$Parts) {
        if ($Refresh) { ./check-post.ps1 -Refresh } else { ./check-post.ps1 }
    }
    lake build +Classification.General.BlockSearch:dynlib +Classification.General.BlockCover +Classification.General.WideExit +Classification.General.UnitCriterion +Classification.General.LossCriterion +Classification.General.UnitDeadline +Classification.General.UnitSeven
    if ($LASTEXITCODE) { throw 'Block graph definitions or soundness proof failed' }
    $arguments = @('--jobs', "$Jobs", '--resume')
    if ($Parts) { $arguments += @('--parts', $Parts) }
    python -B $worker @arguments
    if ($LASTEXITCODE) { throw 'A graph check failed' }
    if ($Parts) { return }

    $out = '.lake/build/lib/lean/Classification/Native'
    $libs = @()
    if ($env:OS -eq 'Windows_NT') {
        $root = (Resolve-Path -LiteralPath '.lake/build/lib/lean').Path
        $env:PATH = "$root;$oldPath"
        foreach ($dep in 'BlockEval', 'BlockSearch') {
            $libs += "--load-dynlib=$root/Classification_General_$dep.dll"
        }
    }
    foreach ($name in 'BlockArrays', 'BlockData', 'BlockPost') {
        lake env lean @libs -o "$out/$name.olean" "Classification/Native/$name.lean"
        if ($LASTEXITCODE) { throw "Graph aggregate failed at $name" }
    }
    $expected = @{
        'Classification.General.Block.Graph.coefficient' = $false
        'Classification.General.Block.checked_speed' = $false
        'Classification.General.Block.Jobs.scalar_checks' = $false
        'Classification.General.Block.Jobs.groups_checked' = $false
        'Classification.General.Block.Jobs.of_checked' = $false
        'Classification.Native.Block.arrays_checked' = $true
        'Classification.Native.Block.checked' = $true
        'Classification.Native.Block.missing_speeds' = $true
        'Classification.Native.Block.all_speeds' = $true
        'Classification.Native.Block.speed_by_key' = $true
        'Classification.Native.Post.all_remaining' = $true
        'Classification.Native.Post.through127' = $true
        'Classification.General.UnitTurn.propagate7' = $false
        'Classification.General.UnitTurn.from17' = $false
        'Classification.Native.Post.from7' = $true
        'Classification.Native.Post.from17' = $true
        'Classification.General.UnitPrice.extra_ok' = $false
        'Classification.General.UnitPrice.requested' = $false
        'Classification.Native.Post.deadlines' = $true
        'Classification.General.UnitTurn.from_seed' = $false
        'Classification.General.UnitTurn.eventually_persistent' = $false
        'Classification.General.Physical.Post.meet_of_often' = $false
        'Classification.Native.Post.via_often' = $true
        'Classification.General.UnitTurn.exclude' = $false
        'Classification.General.Physical.Post.meet_of_losses' = $false
        'Classification.Native.Post.via_losses' = $true
        'Classification.General.CutGap.split_pace' = $false
        'Classification.General.Physical.Post.wide_split' = $false
        'Classification.General.Physical.Post.meet_of_units' = $false
        'Classification.Native.Post.via_units' = $true
        'Classification.Native.Post.through42' = $true
    }
    foreach ($index in 0..11) {
        $expected[('Classification.Native.Block.ok{0:d2}' -f $index)] = $true
    }
    $audit = @('import Classification.Native.BlockPost')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Block axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected block axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete block axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    $env:PATH = $oldPath
    Pop-Location
}
