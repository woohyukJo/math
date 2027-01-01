"""Generate or check the twenty centered jobs and bound native worker count."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1] / "lean"
GENERAL = ROOT / "Classification" / "General"
NATIVE = ROOT / "Classification" / "Native"
OUT = ROOT / ".lake/build/lib/lean"
DST = OUT / "Classification" / "Native"
REPORT = ROOT / ".lake/build/center-check"
DLL = OUT / "Classification_General_CenterEval.dll"


def proposals():
    from verify_short_carry import build, cycles

    requests = (GENERAL / "ExitRequests.lean").read_text(encoding="utf-8")
    section = requests.split("def centered :", 1)[1].split("def Request.center")[0]
    rows = []
    for key in re.findall(r"\((\d+),(\d+),(\d+),(-?\d+)\)", section):
        b, x, g, a = map(int, key)
        rows.append((b, x, dict(cycles(b))[x], g, a, int(b == 18 and a == 2)))
    if len(rows) != 20:
        raise ValueError("Expected twenty explicitly listed requests")
    source = (HERE / "centered_cells.c").read_text(encoding="utf-8")
    # Ask the original search to print the proposed shifts as well.
    anchor = "b,x,len,id,A,zero,charts,peak,lead);"
    if source.count(anchor) != 1:
        raise ValueError("Missing the proposal output site")
    source = source.replace(anchor, anchor +
        '\n        for(int p=0;p<len;p++)printf("%d ",p%G==id?shift[p]:0);printf("\\n");')
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "center_shift.c"
        path.write_text(source, encoding="utf-8")
        exe = Path(tmp) / ("center_shift.exe" if os.name == "nt" else "center_shift")
        build(exe, path)
        data = "".join(" ".join(map(str, row))+"\n" for row in rows)
        lines = subprocess.check_output([exe], input=data, text=True).splitlines()
    if len(lines) != len(rows)*2:
        raise ValueError("Unexpected proposal output")
    for index, row in enumerate(rows):
        key = tuple(map(int, lines[2*index].split()[:6]))
        offsets = list(map(int, lines[2*index+1].split()))
        if row != key or len(offsets) != key[2]:
            raise ValueError("Mismatched proposal")
        yield (*row[:5], offsets)


def files():
    jobs = list(proposals())
    src = ["import Classification.General.CenterEval", "",
           "/-! Parameters proposed by the centered inverse search. The offset",
           "list is indexed by the phase at a center, modulo the full period. -/",
           "namespace Classification.General.Center", ""]
    for i, (b, x, ell, g, a, off) in enumerate(jobs):
        vals = ",".join(map(str, off))
        src.append(f"def job{i} : Job := ⟨{b},{x},{ell},{g},{a},[{vals}]⟩")
    names = ",".join(f"job{i}" for i in range(len(jobs)))
    src.extend(["", f"def jobs := [{names}]", "", "end Classification.General.Center", ""])
    yield GENERAL / "CenterInputs.lean", "\n".join(src)
    for i in range(len(jobs)):
        yield NATIVE / f"CenterPart{i}.lean", (
            "import Classification.General.CenterInputs\n\n"
            "namespace Classification.Native.Center\n\n"
            "open General.Center\n\n"
            f"theorem ok{i} : test job{i} = true := by native_decide\n\n"
            "end Classification.Native.Center\n")


def run(args):
    if args.check or args.emit:
        for path, content in files():
            if args.check:
                if path.read_text(encoding="utf-8") != content:
                    raise SystemExit("Different generated file: " + str(path))
            else:
                path.write_text(content, encoding="utf-8")
        return
    log = REPORT / "progress.log"
    if args.status:
        print("\n".join(log.read_text(encoding="utf-8").splitlines()[-22:])
              if log.exists() else "No centered runs recorded.")
        return
    REPORT.mkdir(exist_ok=True, parents=True)
    DST.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(OUT))
    env["PATH"] = str(OUT) + os.pathsep + env["PATH"]
    stamp = sha256(subprocess.check_output(["lean", "--version"], cwd=ROOT))
    for name in ("CenterEval", "CenterInputs"):
        stamp.update((GENERAL / f"{name}.lean").read_bytes())
        stamp.update((OUT / f"Classification/General/{name}.olean").read_bytes())
    libs = []
    if os.name == "nt":
        libs = [f"--load-dynlib={DLL}"]
        stamp.update(DLL.read_bytes())

    def note(s):
        line = datetime.now(timezone.utc).isoformat(timespec="seconds") + " " + s
        print(line, flush=True)
        with log.open("a", encoding="utf-8") as f:
            f.write(line+"\n")

    def one(index):
        label = f"CenterPart{index}"
        src = NATIVE / f"{label}.lean"
        dst = DST / f"{label}.olean"
        meta = REPORT / f"{label}.json"
        diag = REPORT / f"{label}.log"
        h = stamp.copy()
        h.update(src.read_bytes())
        key = h.hexdigest()
        if args.resume and dst.is_file() and meta.is_file():
            old = json.loads(meta.read_text(encoding="utf-8"))
            if (key == old["key"] and sha256(dst.read_bytes()).hexdigest() == old["out"]):
                note(label + " reused")
                return True
        start = datetime.now(timezone.utc)
        cmd = ["lean", *libs, "-o", str(dst), str(src)]
        with diag.open("wb") as f:
            with subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=f,
                                  stderr=subprocess.STDOUT,
                                  creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)) as p:
                note(f"{label} started, pid {p.pid}")
                code = p.wait()
        seconds = (datetime.now(timezone.utc)-start).total_seconds()
        if code or diag.stat().st_size or not dst.exists():
            note(f"{label} failed after {seconds:.2f}s, inspect {diag.name}")
            return False
        info = dict(key=key, out=sha256(dst.read_bytes()).hexdigest(), seconds=seconds)
        meta.write_text(json.dumps(info), encoding="utf-8")
        note(f"{label} ok {seconds:.2f}s")
        return True

    order = [19, 18, 14, 15, 17, 16, 13, 12, *reversed(range(12))]
    if args.parts:
        wanted = {int(part) for part in args.parts.split(",")}
        if not wanted.issubset(order):
            raise ValueError("Bad centered part")
        order = [j for j in order if j in wanted]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        result = list(pool.map(one, order))
    note(f"{sum(result)}/{len(result)} passed or reused.")
    if not all(result):
        raise SystemExit("Centered batch failed")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    for flag in ("check", "emit", "status"):
        mode.add_argument("--"+flag, action="store_true")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    parser.add_argument("--parts")
    parser.add_argument("--resume", action="store_true")
    run(parser.parse_args())
