"""Generate the stand-alone first page from the manuscript source."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
source = (ROOT/"BinaryDigitalRivers.tex").read_text(encoding="utf-8")
head,marker,tail = source.partition("% END_ONE_PAGE")
if not marker or not tail:
    raise ValueError("Missing first-page delimiter")
head = "\n".join(line for line in head.splitlines()
                 if not line.startswith((r"\address",r"\email")))
head = head.replace("pdftitle={Coalescence of binary digital rivers}",
                    "pdftitle={Coalescence of binary digital rivers - One-page summary}")
stage = ROOT/"tmp"
stage.mkdir(exist_ok=True)
(stage/"OnePage.tex").write_text(head+"\n\\end{document}\n",encoding="utf-8",newline="\n")
