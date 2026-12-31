# Check the post-hold reduction using the two independently audited inputs.
# On a new checkout build the inputs first, or specify -Refresh.
[CmdletBinding()]
param(
    [ValidateRange(1, 3)][int] $Threads = 2,
    [switch] $Refresh
)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = "$Threads"
    if ($Refresh) {
        ./check-ordered.ps1 -Threads $Threads
        ./check-peaks.ps1 -Resume -Jobs $Threads -ReserveGiB 8
    }
    foreach ($inputModule in 'OrderedData', 'PeakData') {
        if (!(Test-Path -LiteralPath ".lake/build/lib/lean/Classification/Native/$inputModule.olean")) {
            throw "Build $inputModule first or run check-post.ps1 -Refresh"
        }
    }
    lake build +Classification.General.StartCriterion
    if ($LASTEXITCODE) { throw 'Post-hold reduction build failed' }
    $out = '.lake/build/lib/lean/Classification/Native/Post.olean'
    lake env lean -o $out Classification/Native/Post.lean
    if ($LASTEXITCODE) { throw 'Native post-hold integration failed' }
    $expected = @{
        'Classification.General.Physical.Post.checked' = $false
        'Classification.General.Physical.Post.counts' = $false
        'Classification.General.Physical.Post.meet_iff' = $false
        'Classification.Native.Post.remaining_of_large' = $false
        'Classification.Native.Post.peaks' = $true
        'Classification.Native.Post.speeds' = $true
        'Classification.Native.Post.meet_iff' = $true
        'Classification.Native.Post.meet_iff_from67' = $true
        'Classification.General.CutGap.split_ordinary' = $false
        'Classification.General.Physical.Post.meet_of_starts' = $false
        'Classification.Native.Post.meet_of_starts' = $true
        'Classification.Native.Post.meet_of_starts_from67' = $true
    }
    $audit = @('import Classification.Native.Post')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Ordered axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected post-hold axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete post-hold axiom report' }
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
