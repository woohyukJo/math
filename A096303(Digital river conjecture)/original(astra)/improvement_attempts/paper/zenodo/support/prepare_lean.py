"""Extract the exact import closure of Main from the proof revision.

Run from any directory in the working repository. Writes only to a fresh
directory inside the local staging area. No other modules are included.
"""
from pathlib import Path
from subprocess import check_output
import re

HERE = Path(__file__).resolve().parent
WORK = HERE.parent / "tmp"
PROJECT = HERE.parents[4]
REVISION = "9522e7dc1d4ef6551233f483af526b32796328d7"
SRC = WORK / "A096303-Lean"


def original(name):
    return check_output(["git", "show", f"{REVISION}:./lean/{name}"], cwd=PROJECT)


def main():
    modules = {}
    queue = ["Main"]
    while queue:
        mod = queue.pop()
        if mod in modules:
            continue
        data = original(mod + ".lean")
        modules[mod] = data
        deps = re.findall(r"^import\s+(\w+)\s*$", data.decode("utf-8"), re.M)
        queue.extend(deps)
    assert "DRBaseHand" in modules and "Statement" in modules
    assert not {"DRCert", "DRLap", "DRPhase", "DRDensity"}.intersection(modules)
    SRC.mkdir(parents=True, exist_ok=False)
    for mod, data in sorted(modules.items()):
        (SRC / (mod + ".lean")).write_bytes(data)
    for name in ["lean-toolchain", "CheckCand.lean"]:
        (SRC / name).write_bytes(original(name))
    package = ['name = "binary_rivers"', 'defaultTargets = ["Main"]', '']
    for mod in sorted(modules):
        package += ["[[lean_lib]]", f'name = "{mod}"', ""]
    (SRC / "lakefile.toml").write_text("\n".join(package), encoding="utf-8", newline="\n")
    for f in ["Audit.lean", "Check.lean", "verify.py", "README.md", "LICENSE"]:
        (SRC / f).write_bytes((HERE / "lean" / f).read_bytes().replace(b"\r\n", b"\n"))
    print(f"{len(modules)} original proof modules", sorted(modules))
    print("Staged in", SRC)


if __name__ == "__main__":
    main()
