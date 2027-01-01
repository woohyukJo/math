# One native computation covers all broad rows.
[CmdletBinding()]
param([ValidateRange(1, 2)][int] $Threads = 1)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
$oldPath = $env:PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = "$Threads"
    lake build +Classification.General.PreInvEval:dynlib +Classification.General.PreInvCover
    if ($LASTEXITCODE) { throw 'Inverse definitions or soundness proof failed' }
    $out = '.lake/build/lib/lean/Classification/Native'
    $null = New-Item -ItemType Directory -Force -Path $out
    $libs = @()
    if ($env:OS -eq 'Windows_NT') {
        $lib = (Resolve-Path -LiteralPath '.lake/build/lib/lean').Path
        $env:PATH = "$lib;$oldPath"
        $libs = @("--load-dynlib=$lib/Classification_General_PreInvEval.dll")
    }
    lake env lean @libs -o "$out/PreInvData.olean" Classification/Native/PreInvData.lean
    if ($LASTEXITCODE) { throw 'Inverse comparison failed' }
    $expected = @{
        'Classification.General.PreInv.low_bound' = $false
        'Classification.General.PreInv.four_digits' = $false
        'Classification.General.PreInv.initial_mem' = $false
        'Classification.General.PreInv.preimage_mem' = $false
        'Classification.General.PreInv.step_mem' = $false
        'Classification.General.PreInv.inverse_ok' = $false
        'Classification.General.PreInv.lifetime' = $false
        'Classification.General.PreTail.listed_in_row' = $false
        'Classification.General.PreTail.listed' = $false
        'Classification.Native.PreInv.tested' = $true
        'Classification.Native.PreInv.listed' = $true
    }
    $audit = @('import Classification.Native.PreInvData')
    $audit += @($expected.Keys | Sort-Object | ForEach-Object { "#print axioms $_" })
    $report = @($audit | lake env lean --stdin)
    if ($LASTEXITCODE) { throw 'Inverse axiom report failed' }
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        Write-Output $line
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool))*\])$") {
            throw "Unexpected inverse axiom entry: $line"
        }
        $name = $Matches[1]
        if (!$expected.ContainsKey($name) -or $expected[$name] -ne $line.Contains('Lean.ofReduceBool')) {
            throw "Unexpected native dependency for $name"
        }
        $expected.Remove($name)
    }
    if ($expected.Count) { throw 'Incomplete inverse axiom report' }
} finally {
    $env:PATH = $oldPath
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
