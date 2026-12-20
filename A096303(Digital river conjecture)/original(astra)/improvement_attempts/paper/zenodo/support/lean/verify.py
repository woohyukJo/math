"""Build the archived proof and reject unapproved axiom dependencies."""
from pathlib import Path
import re
import sys
from subprocess import run

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(*args):
    cmd = ["lake", *args]
    p = run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    out = p.stdout + p.stderr
    print(out, end="")
    if p.returncode or re.search(r"(?im)\b(?:error|warning):|sorryAx|Lean\.ofReduceBool", out):
        raise SystemExit("Check failed: " + " ".join(cmd))
    return out


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    check("build")
    for file, count, required in [
        ("Check.lean", 1, ["A096303.statement"]),
        ("CheckCand.lean", 77, ["DR.Cand.conjecture", "DR.Cand.R3.at1930"]),
        ("Audit.lean", 5, ["BinaryAudit.binary", "BinaryAudit.commonTail", "BinaryAudit.firstHit"]),
    ]:
        out = check("env", "lean", file)
        lines = re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]", out, re.M)
        if len(lines) != count or any(name not in dict(lines) for name in required):
            raise SystemExit("Missing axiom report in " + file)
        for name, axioms in lines:
            if not set(axioms.split(", ")) <= ALLOWED:
                raise SystemExit("Unexpected axioms of " + name)
    print("All three axiom checks passed.")
