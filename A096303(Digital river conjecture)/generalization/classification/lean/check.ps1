$ErrorActionPreference = "Stop"
Push-Location -LiteralPath $PSScriptRoot
try {
    lake build
    if ($LASTEXITCODE) { throw "Build failed" }
    $report = @()
    foreach ($file in @("Check.lean","Audit.lean")) {
        $out = lake env lean $file
        if ($LASTEXITCODE) { throw ($out -join [Environment]::NewLine) }
        $report += $out
    }
    $lines = @($report | Where-Object { $_ -match "depends on axioms:" })
    if ($lines.Count -ne 225) { throw "Incomplete audit" }
    foreach ($name in @("Classification.classification", "Classification.statement", "Classification.ordinary",
                         "Classification.base2", "Classification.base4", "Audit.classification", "Audit.quaternary", "Audit.zeroCycle", "Classification.oddClass",
                         "Classification.Meet.cycle",
                         "Classification.SameCycle.align",
                         "Classification.equalResidue_iff",
                         "Classification.CycleTable.cycle",
                         "Classification.octalNecessary",
                         "Classification.decimalNecessary",
                         "Classification.octalLower",
                         "Classification.decimalLower",
                         "Classification.Gate.exitLift",
                         "Classification.Gate.arrival",
                         "Classification.Gate.enter",
                         "Classification.Gate.sevenEntry",
                         "Classification.Gate.place",
                         "Classification.Gate.chainLift",
                         "Classification.Gate.fromChains",
                         "Classification.sixFromNonzero",
                         "Classification.sevenFromBlocks",
                         "Classification.octalFromBlocks",
                         "Classification.decimalFromBlocks",
                         "Classification.decimalOfExact")) {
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
