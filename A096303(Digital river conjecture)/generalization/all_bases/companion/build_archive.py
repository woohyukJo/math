"""Assemble DigitalRivers-Companion.zip from a pinned revision.

    python -B build_archive.py [AUDIT_LOG]

Run from any folder of the repository. The sources come from `git archive`
of REVISION, so local edits and build products never enter the archive.
The optional AUDIT_LOG (output of all_bases/lean/check.ps1 at REVISION) is
stored as AUDIT.txt. Output: generalization/tmp/companion/.
"""
import hashlib
import io
import sys
import tarfile
import zipfile
from pathlib import Path
from subprocess import check_output

REVISION = "7be21bab46d28418ab0d526df5b6eb7d6670b43f"
HERE = Path(__file__).resolve().parent
GEN = HERE.parents[1]                       # generalization/
TOP = GEN.parent                            # A096303(Digital river conjecture)/
OUT = GEN / "tmp" / "companion"
NAME = "DigitalRivers-Companion"
PREFIX = "A096303(Digital river conjecture)/"

LEAN = ["lean"] + [f"generalization/{d}/lean" for d in
                   ("base03", "base04", "base05", "base09", "power_family", "zero_cycle", "all_bases")]
CHECKS = ["generalization/base06/notes", "generalization/base07/notes", "generalization/base08/notes",
          "generalization/all_bases/papers/DigitalRiversInBasesFourSixSevenEight/checks",
          "generalization/power_family/papers/verify.py"]


def tracked():
    raw = check_output(["git", "archive", "--format=tar", REVISION, "--",
                        *[PREFIX + p for p in LEAN + CHECKS]], cwd=TOP.parent)
    with tarfile.open(fileobj=io.BytesIO(raw)) as tar:
        for e in tar:
            if not e.isfile():
                continue
            rel = e.name[len(PREFIX):]
            if any(rel.startswith(c) for c in CHECKS[:3]) and not rel.endswith(".py"):
                continue                    # notes folders: only the scripts
            yield rel, tar.extractfile(e).read()


def main():
    files = dict(tracked())
    assert any(k.endswith("all_bases/lean/Classification.lean") for k in files)
    extra = {"README.md": (HERE / "README.md").read_bytes(),
             "LICENSE": (HERE / "LICENSE").read_bytes(),
             "audit.py": (HERE / "audit.py").read_bytes()}
    if len(sys.argv) > 1:
        extra["AUDIT.txt"] = Path(sys.argv[1]).read_bytes()
    entries = {f"A096303/{k}": v for k, v in files.items()}
    entries.update(extra)
    sums = "".join(f"{hashlib.sha256(v).hexdigest()}  {k}\n" for k, v in sorted(entries.items()))
    entries["SHA256SUMS"] = sums.encode()
    OUT.mkdir(parents=True, exist_ok=True)
    target = OUT / f"{NAME}.zip"
    with zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for k, v in sorted(entries.items()):
            info = zipfile.ZipInfo(f"{NAME}/{k}", date_time=(2026, 12, 22, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, v)
    print(target, len(entries), "files", target.stat().st_size, "bytes")
    print("sha256", hashlib.sha256(target.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
