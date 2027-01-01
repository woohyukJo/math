"""Run graphs, windows, seeds, terminal or signed word checks, with optional reuse by fingerprint.
The corresponding PowerShell scripts build the Lean libraries.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2] / "lean"
GENERAL = ROOT / "Classification/General"
NATIVE = ROOT / "Classification/Native"
LIB = ROOT / ".lake/build/lib/lean"
OUT = LIB / "Classification/Native"
BLOCK_LIBS = ("BlockEval", "BlockSearch")
UNIT_LIBS = ("PeakUpper", "PeakMachine", "PeakCheck", "PeakSkipChain", "PeakSkipRun", "UnitEval")


def record(log, s):
    text = datetime.now(timezone.utc).isoformat(timespec="seconds") + " " + s
    print(text, flush=True)
    with log.open("a", encoding="utf-8") as f:
        f.write(text + "\n")


def run(options):
    prefix = ("Recover" if options.recover else "RevBlock" if options.reverse else
              "Word" if options.words else "Exit" if options.terminals else "Seed" if options.seeds else
              "Unit" if options.units else "Block")
    report = ROOT / ".lake/build" / (prefix.lower() + "-check")
    log_path = report / "progress.log"
    if options.recover:
        engines = ("PeakUpper", "PeakMachine", "PeakCheck", "RecoverEval")
        inputs = "RecoverInputs"
        modules = (*engines, inputs, "PeakSkip")
    elif options.reverse:
        engines = ("BlockEval", "BlockSearch", "Mass", "MassGrid", "RevBlockEval")
        inputs = "RevBlockInputs"
        modules = (*engines, inputs)
    elif options.words:
        engines = ("PeakUpper", "PeakMachine", "PeakCheck", "ExitEval", "ExitTable", "WordEval", "WordFast")
        inputs = "ExitInputs"
        modules = (*engines, inputs, "PeakSkip")
    elif options.terminals:
        engines = ("PeakUpper", "PeakMachine", "PeakCheck", "ExitEval", "ExitTable")
        inputs = "ExitInputs"
        modules = (*engines, inputs, "PeakSkip")
    elif options.seeds:
        engines = (*UNIT_LIBS, "SeedEval")
        inputs = "SeedInputs"
        modules = (*engines, inputs, "PeakSkip", "UnitInputs")
    elif options.units:
        engines = UNIT_LIBS
        inputs = "UnitInputs"
        modules = (*engines, inputs, "PeakSkip")
    else:
        engines = BLOCK_LIBS
        inputs = "BlockJobs"
        modules = (*engines, inputs)

    def note(s):
        record(log_path, s)

    jobs = (GENERAL / f"{inputs}.lean").read_text(encoding="utf-8")
    parts = re.findall(r"def part(\d+) : List (?:Job|Case|Task)", jobs)
    if not parts or len(set(parts)) != len(parts):
        raise ValueError("Missing or duplicate part names.")
    if options.parts:
        wanted = {str(int(q)).zfill(len(parts[0])) for q in options.parts.split(",")}
        if not wanted.issubset(parts):
            raise ValueError("Unknown part")
        parts = [p for p in parts if p in wanted]
    if options.status:
        print("\n".join(log_path.read_text(encoding="utf-8").splitlines()[-18:]) if
              log_path.exists() else "No block checks recorded.")
        return
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(LIB))
    env["PATH"] = str(LIB) + os.pathsep + env["PATH"]
    libs = []
    if os.name == "nt":
        libs = [LIB / f"Classification_General_{m}.dll" for m in engines]
    stamp = sha256(subprocess.check_output(["lean", "--version"], cwd=ROOT))
    for name in modules:
        stamp.update((GENERAL / f"{name}.lean").read_bytes())
        stamp.update((LIB / f"Classification/General/{name}.olean").read_bytes())
    for lib in libs:
        stamp.update(lib.read_bytes())
    report.mkdir(exist_ok=True, parents=True)
    OUT.mkdir(exist_ok=True, parents=True)

    def one(j):
        label = f"{prefix}Part{j}"
        src = NATIVE / f"{label}.lean"
        out = OUT / f"{label}.olean"
        status = report / f"{label}.json"
        diagnostic = report / f"{label}.log"
        dig = stamp.copy()
        dig.update(src.read_bytes())
        digest = dig.hexdigest()
        if options.resume and out.exists() and status.exists():
            prev = json.loads(status.read_text(encoding="utf-8"))
            if prev["input"] == digest and prev["output"] == sha256(out.read_bytes()).hexdigest():
                note(label + " reused")
                return True
        start = datetime.now(timezone.utc)
        cmd = ["lean", *[f"--load-dynlib={path}" for path in libs],
               "-o", str(out), str(src)]
        with diagnostic.open("wb") as log:
            with subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=log,
                                  stderr=subprocess.STDOUT,
                                  creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)) as proc:
                note(f"{label} started, pid {proc.pid}")
                rc = proc.wait()
        secs = (datetime.now(timezone.utc)-start).total_seconds()
        if rc or diagnostic.stat().st_size or not out.exists():
            note(f"{label} failed after {secs:.2f}s, exit {rc}, inspect {diagnostic.name}")
            return False
        saved = dict(input=digest, output=sha256(out.read_bytes()).hexdigest(), seconds=secs)
        status.write_text(json.dumps(saved), encoding="utf-8")
        note(f"{label} ok {secs:.2f}s")
        return True

    note(f"Requested {len(parts)} parts with {options.jobs} workers.")
    with ThreadPoolExecutor(max_workers=options.jobs) as pool:
        results = list(pool.map(one, parts))
    note(f"{sum(results)}/{len(results)} passed or reused.")
    if not all(results):
        raise SystemExit(f"One or more {prefix} checks failed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    kind = parser.add_mutually_exclusive_group()
    kind.add_argument("--units", action="store_true")
    kind.add_argument("--seeds", action="store_true")
    kind.add_argument("--terminals", action="store_true")
    kind.add_argument("--words", action="store_true")
    kind.add_argument("--reverse", action="store_true")
    kind.add_argument("--recover", action="store_true")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--status", action="store_true")
    parser.add_argument("--parts")
    run(parser.parse_args())
