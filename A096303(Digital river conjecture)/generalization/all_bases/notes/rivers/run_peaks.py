"""Run the optional native Lean peak jobs with bounded memory and concurrency.

check-peaks.ps1 builds the pure definitions and calls this worker pool. To
inspect progress, run this file with --status from any working directory.
All worker files are standalone lean commands. Successful modules can be
reused after interruption with --resume, subject to the input fingerprint.
"""
import argparse
import ctypes
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time

from emit_peaks import GENERAL, NATIVE, ROOT, batches, rows

LIB = ROOT / ".lake" / "build" / "lib" / "lean"
OUT = LIB / "Classification" / "Native"
LOG = ROOT / ".lake" / "build" / "peak-check"
DLLS = ["PeakUpper", "PeakMachine", "PeakCheck", "PeakSkipChain", "PeakSkipRun", "PeakPayload"]
GIB = 1 << 30


def available():
    """Current available physical memory, in GiB."""
    if os.name == "nt":
        class Status(ctypes.Structure):
            _fields_ = [("size", ctypes.c_uint32), ("load", ctypes.c_uint32),
                        ("total", ctypes.c_uint64), ("free", ctypes.c_uint64),
                        ("other", ctypes.c_uint64 * 5)]
        status = Status()
        status.size = ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        return status.free / GIB
    return os.sysconf("SC_AVPHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") / GIB


def settings():
    env = dict(os.environ, LEAN_PATH=str(LIB), LEAN_NUM_THREADS="1")
    env["PATH"] = str(LIB) + os.pathsep + env["PATH"]
    if os.name != "nt":
        return env, []
    libs = [LIB / f"Classification_General_{name}.dll" for name in DLLS]
    for path in libs:
        if not path.is_file():
            raise SystemExit(f"Missing {path}. Run check-peaks.ps1 first.")
    return env, libs


def fingerprint(libs):
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT)
    items = [GENERAL / "PeakInputs.lean", GENERAL / "PeakPayload.lean", *libs]
    items += sorted((LIB / "Classification" / "General").glob("Peak*.olean"))
    # Do not invalidate the arithmetic workers when only a downstream
    # aggregate proof gets rebuilt.
    names = {f"{s}.olean" for s in [*DLLS, "PeakInputs", "PeakSkip"]}
    stamp = sha256(version)
    for path in items:
        if path.suffix != ".olean" or path.name in names:
            stamp.update(path.read_bytes())
    return stamp


def label(i):
    return f"PeakPart{i:03d}"


def result_path(i):
    return LOG / f"{label(i)}.json"


def read_result(i):
    path = result_path(i)
    return json.loads(path.read_text(encoding="utf8")) if path.exists() else {}


def cached(i, digest):
    done = read_result(i)
    if done.get("digest") != digest or done.get("status") != "ok":
        return False
    out = OUT / f"{label(i)}.olean"
    return out.exists() and done["olean"] == sha256(out.read_bytes()).hexdigest()


def save(i, state):
    path = result_path(i)
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf8")
    temp.replace(path)


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def report(message):
    line = f"{now()} {message}"
    print(line, flush=True)
    with (LOG / "progress.log").open("a", encoding="utf8") as log:
        log.write(line + "\n")


def subset(spec, n):
    if not spec:
        return list(range(n))
    indices = [int(i) for i in spec.split(",")]
    if not indices or len(indices) != len(set(indices)) or min(indices) < 0 or max(indices) >= n:
        raise SystemExit(f"Invalid part list. Use distinct numbers from 0 to {n - 1}.")
    return indices


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4, choices=range(1, 8))
    p.add_argument("--reserve", type=float, default=8.0, help="free GiB to leave before launching")
    p.add_argument("--parts", help="comma-separated part numbers, default all")
    p.add_argument("--resume", action="store_true")
    p.add_argument("--status", action="store_true")
    args = p.parse_args()
    parts = list(batches(rows()))
    ids = subset(args.parts, len(parts))
    if args.status:
        results = [read_result(i) for i in ids]
        done = [r for r in results if r.get("status") == "ok"]
        active = [r for r in results if r.get("status") == "running"]
        elapsed = sum(x["seconds"] for x in done)
        print(f"{len(done)}/{len(ids)} passed, {elapsed:.1f} worker seconds, {available():.1f} GiB free")
        spent = 0
        for r in results:
            if r.get("status") in ("running", "failed", "interrupted"):
                end = datetime.fromisoformat(r["finished"]) if "finished" in r else datetime.now(timezone.utc)
                seconds = (end - datetime.fromisoformat(r["started"])).total_seconds()
                if r["status"] == "running":
                    spent += seconds
                print(f"{r['name']} {r['status']} {seconds:.0f}s, bases {r['bases'][0]} to {r['bases'][1]}")
        if done and active:
            scale = elapsed / sum(x["cost"] for x in done)
            remaining = sum(parts[i][1] for i in ids if read_result(i).get("status") != "ok")
            estimate = max(0, scale * remaining - spent) / len(active) / 60
            print(f"Approximate time remaining at {len(active)} workers: {estimate:.1f} minutes")
        return
    if args.reserve < 0:
        p.error("--reserve must be nonnegative")
    LOG.mkdir(parents=True, exist_ok=True)
    OUT.mkdir(parents=True, exist_ok=True)
    env, libs = settings()
    base = fingerprint(libs)
    digests = {}
    for i in ids:
        stamp = base.copy()
        stamp.update((NATIVE / f"{label(i)}.lean").read_bytes())
        digests[i] = stamp.hexdigest()
    todo = [i for i in ids if not args.resume or not cached(i, digests[i])]
    if not args.parts:
        todo.sort(key=lambda i: parts[i][1], reverse=True)
    total = len(todo)
    active, failures = {}, []
    began = time.monotonic()
    report(f"{total} pending, {len(ids)-total} reused, {args.jobs} workers, {available():.1f} GiB free")
    try:
        while todo or active:
            for i, (proc, log, started, state) in list(active.items()):
                if proc.poll() is None:
                    continue
                log.close()
                seconds = time.monotonic() - started
                out = OUT / f"{label(i)}.olean"
                ok = proc.returncode == 0 and out.exists()
                state.update(status="ok" if ok else "failed", seconds=round(seconds, 3),
                             finished=now(), code=proc.returncode)
                if ok:
                    state["olean"] = sha256(out.read_bytes()).hexdigest()
                else:
                    failures.append(i)
                save(i, state)
                del active[i]
                report(f"{label(i)} {state['status']} {seconds:.2f}s "
                       f"({total-len(todo)-len(active)}/{total}), {available():.1f} GiB free")
            if todo and len(active) < args.jobs and available() >= args.reserve + 0.5:
                i = todo.pop(0)
                chunk, cost = parts[i]
                cmd = ["lean", *[f"--load-dynlib={path}" for path in libs],
                       "-o", str(OUT / f"{label(i)}.olean"), str(NATIVE / f"{label(i)}.lean")]
                log = (LOG / f"{label(i)}.log").open("wb")
                proc = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT,
                                        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
                state = dict(name=label(i), digest=digests[i], status="running", started=now(),
                             bases=[chunk[0].b, chunk[-1].b], cost=cost, pid=proc.pid)
                active[i] = (proc, log, time.monotonic(), state)
                save(i, state)
                report(f"{label(i)} started, bases {chunk[0].b} to {chunk[-1].b}, pid {proc.pid}")
            time.sleep(0.5 if active else 2.0)
    finally:
        for i, (proc, log, _, state) in active.items():
            proc.terminate()
            proc.wait()
            log.close()
            state.update(status="interrupted", finished=now())
            save(i, state)
    report(f"Elapsed {time.monotonic() - began:.2f}s. Failed parts: {failures}")
    if failures:
        raise SystemExit(f"See individual logs in {LOG}")


if __name__ == "__main__":
    main()
