"""Check each complementary label. With --grid also regenerate the split."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_row_scan import BANDS, build, costs, scan

HERE = Path(__file__).resolve().parent
COVERED = tuple(i for i in BANDS if i <= 14)


def groups(b, ell):
    v = ell
    while (d := gcd(v, b)) > 1:
        v //= d
    return ell // v


def encode(rows):
    return "".join(" ".join(map(str, r))+"\n" for r in rows).encode("ascii")


def batch(exe, rows, jobs, *args):
    if not rows:
        return []
    def part(chunk):
        data = subprocess.check_output([exe, *args], input=encode(chunk))
        out = [tuple(map(int, x.split())) for x in data.splitlines()]
        assert len(out) == len(chunk)
        return out

    size = min(jobs, len(rows))
    chunks = [rows[i::size] for i in range(size)]
    out = [None]*len(rows)
    with ThreadPoolExecutor(max_workers=size) as pool:
        for i, values in enumerate(pool.map(part, chunks)):
            out[i::size] = values
    return out


def replay(certs, exes, jobs):
    extra = [r for r in certs if r[-1]]
    assert all(257 <= r[0] <= 1024 for r in extra)
    potentials = batch(exes["potential"], [r[:2] + r[-2:] for r in extra],
                       jobs, "selected")
    gains = {}
    for c, p in zip(extra, potentials, strict=True):
        assert len(p) == 4 and p[:3] == c[:3]
        gains[c[:3]] = p[3]
    tests = batch(exes["rows"], [r[:13] for r in certs], jobs)
    inv = []
    need = {}
    for row, t in zip(certs, tests, strict=True):
        b, x, ell, g, n = row[:5]
        assert len(t) == 8 and row[:3] == t[:3]
        assert 6 <= g <= max(t[3], gains.get(row[:3], 0))
        assert t[5] > 0 and t[6] > 0 and t[7] >= 0
        assert 1 <= n <= t[4] <= min(49, groups(b, ell))
        if n < t[4]:
            assert b <= 1024
            inv.append((b, x, ell, groups(b, ell), g))
            need[row[:3]] = n
    inverses = batch(exes["inverse"], inv, jobs)
    for r, t in zip(inv, inverses, strict=True):
        assert t[:4] == r[:4] and len(t) == 6 + r[3]
        assert 1 <= t[4] <= need[r[:3]]
    print("Additional labels, potential tables, inverse checks, separate tests",
          len(certs), len(extra), len(inv), sum(r[9] == 0 for r in certs))
    print("Upper and lower samples, lookups",
          [sum(q[i] for q in tests) for i in (5, 6, 7)], flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=min(10, os.cpu_count() or 1))
    p.add_argument("--grid", action="store_true")
    p.add_argument("--band", type=int, choices=COVERED, nargs="+")
    args = p.parse_args()
    if args.jobs < 1:
        p.error("Choose at least one worker.")
    costs()
    data = (HERE / "row_prices.txt").read_bytes().splitlines()
    rows = [tuple(map(int, s.split())) for s in data]
    assert rows and all(len(r) == 15 for r in rows)
    assert all(257 <= r[0] < 65536 and (r[-1] or not r[-2]) for r in rows)
    assert rows == sorted(rows) and len(rows) == len(set(r[:3] for r in rows))
    sources = dict(rows="../rivers/row_replay.c", potential="verify_ordered_charge.c",
                   inverse="../rivers/verify_radix_band.c")
    if args.grid:
        sources["split"] = "../rivers/row_scan.c"
    with TemporaryDirectory() as tmp:
        exes = {}
        for key, source in sources.items():
            exes[key] = Path(tmp) / (key + (".exe" if os.name == "nt" else ""))
            build(exes[key], source)
        for k in args.band or COVERED:
            a, z, _ = BANDS[k]
            certs = [r for r in rows if a <= r[0] < z]
            print("Bases", a, "to", z-1, flush=True)
            if args.grid:
                left = scan(exes["split"], k, args.jobs)
                assert left == set(r[:3] for r in certs)
                print("Full split matched", len(left), flush=True)
            replay(certs, exes, args.jobs)
        if not args.grid:
            print("Checked the listed certificates only. Use --grid for coverage.")


if __name__ == "__main__":
    main()
