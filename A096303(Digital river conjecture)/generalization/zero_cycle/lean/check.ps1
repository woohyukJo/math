$ErrorActionPreference = "Stop"
Push-Location -LiteralPath $PSScriptRoot
try {
    lake build
    if ($LASTEXITCODE) { throw "Build failed" }
    $report = lake env lean Check.lean
    if ($LASTEXITCODE) { throw ($report -join [Environment]::NewLine) }
    $independent = lake env lean Audit.lean
    if ($LASTEXITCODE) { throw ($independent -join [Environment]::NewLine) }
    $report = @($report) + @($independent)
    $lines = @($report | Where-Object { $_ -match "depends on axioms:" })
    if ($lines.Count -ne 42) { throw "Missing axiom report" }
    foreach ($name in @("ZeroCycle.statement", "ZeroCycle.aligned", "CycleAudit.zeroClass", "CycleAudit.allDrifts", "ZeroCycle.Short.statement", "CycleAudit.uniform")) {
        if (!($lines | Where-Object { $_.StartsWith("'$name' depends on axioms:") })) {
            throw "Missing axiom report for $name"
        }
    }
    foreach ($line in $lines) {
        if ($line -notmatch "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$") {
            throw $line
        }
    }
    $report | Set-Content -Encoding UTF8 axioms.txt
    $report
} finally {
    Pop-Location
}
