"""Build a Lean project of this archive and audit its axiom reports.

    python audit.py                      # generalization/all_bases/lean
    python audit.py power_family         # generalization/power_family/lean

The expected number of reports and the required declarations are read from
the project's check.ps1, so both checkers apply the same criteria.  Every
report must use at most propext, Classical.choice and Quot.sound.  Set
LEAN_NUM_THREADS to limit parallel elaboration (3 is enough on 32 GB).
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "A096303" / "generalization"
if len(sys.argv) > 2:                    # maintainers: python audit.py all_bases <generalization folder>
    ROOT = Path(sys.argv[2])
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def lake(args, cwd):
    p = subprocess.run(["lake", *args], cwd=cwd, capture_output=True, text=True)
    if p.returncode:
        sys.exit(p.stdout + p.stderr)
    return p.stdout


def main():
    project = ROOT / (sys.argv[1] if len(sys.argv) > 1 else "all_bases") / "lean"
    spec = (project / "check.ps1").read_text(encoding="utf-8")
    count = int(re.search(r"-ne (\d+)\)", spec).group(1))
    names = [n for n in re.findall(r'"([A-Z]\w*(?:\.\w+)+)"', spec) if not n.endswith(".lean")]
    plain = "does not depend on any axioms" in spec
    print("building", project)
    lake(["build"], project)
    lines = []
    for f in ("Check.lean", "Audit.lean"):
        out = lake(["env", "lean", f], project)
        lines += [l for l in out.splitlines()
                  if "depends on axioms:" in l or (plain and "does not depend on any axioms" in l)]
    seen = set()
    for l in lines:
        m = re.match(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])$", l)
        assert m, l
        used = set(filter(None, (m.group(2) or "").split(", ")))
        assert used <= ALLOWED, l
        seen.add(m.group(1))
    assert len(lines) == count, (len(lines), count)
    missing = [n for n in names if n not in seen]
    assert not missing, missing
    print(f"OK: {len(lines)} axiom reports, {len(names)} required declarations, "
          f"axioms within {sorted(ALLOWED)}")


if __name__ == "__main__":
    main()
