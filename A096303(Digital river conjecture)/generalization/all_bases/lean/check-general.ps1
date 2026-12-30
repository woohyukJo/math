# The original check.ps1 and its 1500 entries are independent of this audit.
[CmdletBinding()]
param([ValidateRange(1, 3)][int] $Threads = 2)

$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = "$Threads"
    $spec = Get-Content -LiteralPath 'GeneralCheck.lean' -Encoding utf8
    $modules = @($spec | ForEach-Object {
        if ($_ -match '^import (Classification\.General\.\S+)$') { $Matches[1] }
    })
    if (!$modules.Count) { throw 'No generalization modules found' }
    lake build @modules
    if ($LASTEXITCODE) { throw 'Generalization build failed' }

    $names = @($spec | ForEach-Object {
        if ($_ -match '^#print axioms (\S+)$') { $Matches[1] }
    })
    if (!$names.Count) { throw 'Empty kernel audit' }
    $report = @(lake env lean GeneralCheck.lean)
    if ($LASTEXITCODE) { throw ($report -join [Environment]::NewLine) }
    $seen = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
    # Lean wraps a dependency list after commas for long declaration names.
    # Join only indented continuations of those lists. Diagnostics stay separate.
    $logical = ($report -join "`n") -creplace ",`n[ `t]+", ", "
    foreach ($line in ($logical -split "`n")) {
        if ($line -cnotmatch "^'([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$") {
            throw $line
        }
        if (!$seen.Add($Matches[1])) { throw "Duplicate audit entry for $($Matches[1])" }
    }
    if ($names.Count -ne $seen.Count -or !$seen.SetEquals([string[]]$names)) {
        throw 'Incomplete kernel audit'
    }
    Write-Output "Kernel audit passed for $($seen.Count) declarations"
} finally {
    $env:LEAN_NUM_THREADS = $previous
    Pop-Location
}
