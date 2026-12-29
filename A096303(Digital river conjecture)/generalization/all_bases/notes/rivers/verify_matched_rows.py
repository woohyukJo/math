"""Derive and check both words. Use --grid for a full run."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_row_scan import BANDS, ALL_BANDS, build, costs, generated_costs, scan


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


def find(exe, keys, jobs, gains, lengths, all_periods):
    inputs = [k + (gains.get(k, 0), lengths.get(k, 0)) for k in keys]
    results = batch(exe, inputs, jobs, *(["1"] if all_periods else []))
    found = {}
    for key, row in zip(keys, results, strict=True):
        assert row[:3] == key and len(row) == 18
        basic, run, g, n, success, plus, minus, k, delay, cap, level, a, v, count, final = row[3:]
        b, x, ell = key
        assert 6 <= g == max(basic, gains.get(key, 0))
        assert 1 <= run <= min(49, groups(b, ell))
        assert n == min(run, lengths.get(key, run)) and n >= 1
        assert count >= 0 and success in (0, 1)
        if success:
            assert a == v and a > 0 and final >= 0
            assert 3 <= cap <= delay+1 and 3 <= delay and delay+k <= b//8
            assert 0 <= level <= 12 and 0 <= k <= b//16 and minus+delay+k <= b//6
            assert -(b//6) <= minus < plus <= b//6 and k+1 <= plus
            found[key] = row
    return found, sum(r[-2] for r in results)


def supplement(keys, exes, jobs, all_periods=False):
    keys = sorted(keys)
    found, work = find(exes["rows"], keys, jobs, {}, {}, all_periods)
    left = [k for k in keys if k not in found]
    assert all(257 <= b <= 1024 for b, _, _ in left), [k for k in left if k[0] > 1024][:10]
    gains = {}
    pot = batch(exes["potential"], [k[:2] for k in left], jobs, "auto")
    for key, row in zip(left, pot, strict=True):
        assert row[:3] == key and len(row) == 4
        gains[key] = row[3]

    inv = [k + (groups(k[0], k[2]), gains[k]) for k in left
           if groups(k[0], k[2]) > 1 and gains[k] >= 6]
    lengths = {}
    for q, row in zip(inv, batch(exes["inverse"], inv, jobs), strict=True):
        assert q[:4] == row[:4] and len(row) == 6 + q[3]
        assert 1 <= row[4] <= 2*q[3]+1
        lengths[q[:3]] = row[4]

    final, extra = find(exes["rows"], left, jobs, gains, lengths, all_periods)
    assert set(final) == set(left), sorted(set(left) - set(final))
    found.update(final)
    assert set(found) == set(keys)
    values = list(found.values())
    stats = (len(values), len(left), len(inv), sum(r[6] < r[4] for r in values),
             sum(r[12] > r[11] for r in values), sum(r[14] for r in values),
             work + extra, sum(r[-1] for r in values))
    print("Labels, potentials, inverse runs, shorter strings, longer caps,",
          "samples per side, search lookups, final lookups", stats, flush=True)
    return stats


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=min(12, os.cpu_count() or 1))
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--grid", action="store_true")
    mode.add_argument("--saved", type=Path, help="Use prior partitions for the supplement only.")
    p.add_argument("--all-periods", action="store_true",
                   help="Use MovingRows, including every period from base 257 through 262143.")
    p.add_argument("--band", type=int, choices=ALL_BANDS, nargs="+")
    p.add_argument("--out", type=Path, help="Save primary partitions for later tests.")
    args = p.parse_args()
    if args.jobs < 1:
        p.error("Choose at least one worker.")
    options = ALL_BANDS if args.all_periods else BANDS
    if args.band and any(k not in options for k in args.band):
        p.error("Bands 16 and 17 require --all-periods.")
    if args.out and not args.grid:
        p.error("--out requires --grid.")
    if args.all_periods:
        generated_costs()
    else:
        costs()
    if not args.grid and args.saved is None:
        print("Scalar tests passed. Use --grid to generate and verify the cycles.")
        return
    if args.saved is not None:
        print("Checking the supplement only. The primary word tests are not rerun.")
    sources = dict(rows="../rivers/row_replay.c", potential="verify_ordered_charge.c",
                   inverse="../rivers/verify_radix_band.c")
    if args.grid:
        sources["split"] = "../rivers/row_scan.c"
    with TemporaryDirectory() as tmp:
        exes = {}
        for key, source in sources.items():
            exes[key] = Path(tmp) / (key + (".exe" if os.name == "nt" else ""))
            build(exes[key], source)
        stats = []
        bands = sorted(set(args.band or options))
        for k in bands:
            a, z, _ = options[k]
            print("Bases", a, "to", z-1, flush=True)
            left = scan(exes.get("split"), k, args.jobs, args.out,
                        saved=args.saved, all_periods=args.all_periods)
            stats.append(supplement(left, exes, args.jobs, args.all_periods))
        print("Combined", tuple(map(sum, zip(*stats, strict=True))), flush=True)


if __name__ == "__main__":
    main()
