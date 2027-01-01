# Classification in bases 2 through 256, including the native arithmetic inputs.
# Use -Refresh for a new checkout. This includes the through-127 proof.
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
        ./check-early.ps1 -Refresh -Jobs $Jobs
        ./check-preinv.ps1 -Threads 1
    }
    foreach ($file in 'Through127','CommonExit','PreInvData') {
        if (!(Test-Path -LiteralPath "$out/$file.olean")) {
            throw "Missing $file. Run check-prehold.ps1 -Refresh to prepare all inputs."
        }
    }
    lake build +Classification.General.PreOuter +Classification.General.PreExtractLaw +Classification.General.PreBridgeHit
    if ($LASTEXITCODE) { throw 'Pre-hold analytic proof failed' }
    lake env lean -o "$out/PreHold.olean" Classification/Native/PreHold.lean
    if ($LASTEXITCODE) { throw 'Pre-hold reduction failed' }
    lake env lean -o "$out/Through256.olean" Classification/Native/Through256.lean
    if ($LASTEXITCODE) { throw 'Classification through 256 failed' }
    $expected = @{
        'Classification.General.PreFast.Extract.intervals' = $false
        'Classification.General.PreFast.Extract.windows' = $false
        'Classification.Native.broad' = $true
        'Classification.through256' = $true
        'Classification.meetThrough256' = $true
        'Classification.General.Physical.Pre.price_free' = $false
        'Classification.General.Physical.Pre.clocks' = $false
        'Classification.General.Physical.Pre.OpenBase.inputs' = $false
        'Classification.General.Physical.Pre.active_unit' = $false
        'Classification.General.PreHigh.fast_of_ge' = $false
        'Classification.General.PreNarrow.uniform' = $false
        'Classification.General.PreDelay.verified' = $false
        'Classification.General.PreDelay.bound' = $false
        'Classification.General.PreTerminal.ends' = $false
        'Classification.General.PreTerminal.records_from_line' = $false
        'Classification.General.PreTail.supported_of_launches' = $false
        'Classification.General.PreInner.finite' = $false
        'Classification.General.PreTag.firstLine' = $false
        'Classification.General.PreMiss.firstLine' = $false
        'Classification.General.PreUnitRecord.settle' = $false
        'Classification.General.PreUnitLift.of_lines' = $false
        'Classification.General.Physical.Pre.LocalComparisons.ready' = $false
        'Classification.General.Physical.Pre.Comparisons.source' = $false
        'Classification.Native.inner_law' = $true
        'Classification.Native.from_local_comparisons' = $true
        'Classification.General.PreMesh.large' = $false
        'Classification.General.PreMesh.from_failure' = $false
        'Classification.General.PreTrack.lower' = $false
        'Classification.General.PreNext.table' = $false
        'Classification.General.PreNext.Table.meet' = $false
        'Classification.General.PreFourth.short' = $false
        'Classification.General.Physical.Pre.TransferTables.next' = $false
        'Classification.Native.mesh' = $true
        'Classification.Native.short_image' = $true
        'Classification.Native.from_two_tables' = $true
        'Classification.General.PreLong.law' = $false
        'Classification.General.PreResetInner.law' = $false
        'Classification.General.Physical.Pre.Outer.finite_end' = $false
        'Classification.General.PreFast.transfer' = $false
        'Classification.Native.final_image' = $true
        'Classification.Native.from_programs' = $true
        'Classification.General.PreNearby.flat' = $false
        'Classification.General.PreNearby.meet_law' = $false
        'Classification.General.PreNearby.sparse' = $false
        'Classification.Native.from_images' = $true
        'Classification.General.PreBridge.images' = $false
        'Classification.General.PreBridge.starts' = $false
        'Classification.Native.unit_images' = $true
        'Classification.Native.from_fast' = $true
        'Classification.General.PreFast.programs' = $false
        'Classification.General.PreFast.Sync.to_families' = $false
        'Classification.General.PreFast.March.reach' = $false
        'Classification.Native.from_four' = $true
        'Classification.General.PreFast.four' = $false
        'Classification.General.PreFast.Sync.Series.trace' = $false
        'Classification.General.PreFast.Sync.Ready.agree' = $false
        'Classification.Native.from_selection' = $true
        'Classification.General.PreFast.Prices.checked' = $false
        'Classification.General.PreFast.Prices.lookup' = $false
        'Classification.General.PreFast.Prices.windows' = $false
        'Classification.Native.from_intervals' = $true
        'Classification.Native.PreInv.tested' = $true
        'Classification.Native.early_on_all_rows' = $true
        'Classification.Native.last_clocks' = $true
        'Classification.Native.from_windows_and_release' = $true
        'Classification.through127' = $true
    }
    $audit = @('import Classification.Native.Through256')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Pre-hold axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected pre-hold axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete pre-hold axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
