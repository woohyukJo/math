"""Finite split in WordEntrance. Use --grid for the long calculation."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_frequency_grid import build
from verify_compact_entrance import ROWS, scalar
from verify_crossing_potential import log_bounds, partial
from fractions import Fraction as Q

BANDS = {8: (257, 2048, 64)}
BANDS.update({i: (1 << i, 2 << i, 1 << (i-4)) for i in range(11, 16)})


ALL_BANDS = {**BANDS, 16: (65536, 131072, 512), 17: (131072, 262144, 1024)}


def generated_costs():
    # AutomaticWeight, the profile and its signed transfer
    assert log_bounds(1+Q(2**18, 15))[1]+1+Q(1,11) < 11
    assert log_bounds(Q(16384))[1]+4 < Q(15*11,12)
    assert log_bounds(Q(2))[0] > Q(".6931")
    assert log_bounds(Q(2))[1] < Q(".694")
    assert log_bounds(Q(8,3))[0]-Q(5,8)*log_bounds(Q(5,3))[1] > Q(".6615")
    assert log_bounds(Q(10))[0]-sum(Q(1,t) for t in range(1,6)) > Q(".01")
    assert Q(1,partial(Q(13))) < Q(1,10**5)
    assert partial(Q(7)) > 1000
    assert log_bounds(Q(3))[0] > 1
    assert (1-Q(".02")/160)*(1+Q("2.02")/160) > 1
    assert 1-Q(".38")+Q(".38")**2/2-Q(".38")**3/6+Q(1,3) > 1+Q(1,10**5)
    assert Q(1,1-Q(1,10**5)) < Q(1,1+Q(2,3))*2
    assert log_bounds(Q(160,4))[0] > 2
    B = 16384
    assert Q("1.39")*257 < Q("1.4")*256
    assert 6*2**18+24*(6*4096+1) < 10**8
    assert 19*2**18*10**12 < 2**63
    assert Q("4.2") / (B-1) < Q(".0005")
    z = Q(1)
    for _ in range(3):
        z = min(2*z/3, z/2+Q(".125")/6, z/3+Q(".675")/6)-Q(16,B)
        assert z > (Q(".14") if _ == 2 else Q(".181"))
    assert log_bounds(1+Q(1000,581))[0] > 1
    assert 1/(partial(Q(1))-1)-Q(1,2) < Q(".082")
    assert Q(".5")+log_bounds(Q("1.581"))[0] > Q(".958")
    assert Q(".582")-log_bounds(Q("1.582"))[0] < Q(".124")
    assert (Q(".025")+Q(33,B))*Q(B,B-1) < 1
    assert Q(".055")+Q(61,B) < Q(".06")
    assert Q(".181")/9+Q(44,B)+Q(".06")/B**2 < Q(".04")
    assert Q(".94")-Q(".11")-Q(".06")*B/(B-1) > Q(".75")
    assert Q(".06")*36 < 3
    print("Arithmetic constants for all periods passed.", flush=True)


def costs():
    scalar()
    assert log_bounds(Q(2))[0] > Q(".6931")
    assert partial(Q(7)) > 1000
    assert Q("1.39")*257 < Q("1.4")*256
    assert [(q, s) for q, _, s, _ in ROWS if q <= 65535//15] == list(zip(
        (160, 256, 400, 512, 768, 1000, 1250, 1600, 2000, 2500, 3000, 4000),
        (710, 773, 819, 840, 867, 880, 891, 900, 909, 916, 921, 929)))
    assert 6*65536+24*(6*4096+1) < 10**8


@cache
def inventory(bound=65536):
    # Number of cycles on the units of each odd divisor by Euler's
    # totient and the order of two. The C scan uses direct doubling.
    phi = list(range(bound))
    lp = [0]*bound
    for p in range(2, bound):
        if not lp[p]:
            for j in range(p, bound, p):
                lp[j] = p
                phi[j] -= phi[j]//p
    total = [0]*bound
    short = [0]*bound
    for d in range(3, bound-1, 2):
        h = k = phi[d]
        while k > 1:
            p = lp[k]
            while k % p == 0:
                k //= p
            while h % p == 0 and pow(2, h//p, d) == 1:
                h //= p
        assert pow(2, h, d) == 1
        for b in range(1+d, bound, d):
            total[b] += phi[d]//h
            if b >= 2048 and h <= 10:
                short[b] += phi[d]//h
    return total, short


def scan(exe, band, jobs, out=None, *, saved=None, all_periods=False):
    assert (exe is None) == (saved is not None)
    total, short = inventory(2**18 if all_periods else 65536)
    a, z, parts = ALL_BANDS[band]
    flag = ["1"] if all_periods else []
    count = 14 if all_periods else 11
    if out:
        out.mkdir(exist_ok=True, parents=True)

    def part(j):
        if saved is None:
            data = subprocess.check_output([exe, str(a), str(z), str(parts), str(j), *flag])
        else:
            data = (saved / f"band{band}_{j:04d}.txt").read_bytes()
        *extra, end = data.splitlines()
        assert end.split()[:2] == [b"counts", str(j).encode()]
        t = tuple(map(int, end.split()[2:]))
        assert len(t) == count and min(t) >= 0
        bases = range(a+j, z, parts)
        assert t[4] == len(bases) and t[5] == sum(short[b] for b in bases)
        covered = sum(t[11:]) if all_periods else t[5]
        assert sum(t[:4]) + covered == sum(total[b] for b in bases)
        assert t[0] == len(extra) and t[9] == t[10] >= sum(t[1:4])
        cases = set()
        for r in extra:
            assert r.startswith(b"left ") and len(r.split()) == 12
            b, x, ell, *_ = map(int, r.split()[1:])
            assert b in bases and 0 < x < b-1
            m = (b-1)//gcd(x, b-1)
            assert m % 2 and 1 < ell < m and pow(2, ell, m) == 1
            cases.add((b, x, ell))
        assert len(cases) == len(extra)
        if out:
            (out / f"band{band}_{j:04d}.txt").write_bytes(data)
        return t, cases

    totals = [0]*count
    rest = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for j, (t, labels) in enumerate(pool.map(part, range(parts)), 1):
            totals = [x+y for x, y in zip(totals, t)]
            rest.update(labels)
            if j % 64 == 0 or j == parts:
                print("Band", band, "parts", j, "of", parts, totals, flush=True)
    assert totals[0] == len(rest)
    return rest


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--grid", action="store_true")
    p.add_argument("--band", type=int, choices=BANDS.keys(), nargs="+")
    p.add_argument("--out", type=Path)
    p.add_argument("--jobs", type=int, default=min(14, os.cpu_count() or 1))
    args = p.parse_args()
    if args.jobs < 1:
        p.error("Choose at least one worker.")
    costs()
    total, short = inventory()
    for k, (a, z, _) in BANDS.items():
        print("Range", a, z-1, "all, short", sum(total[a:z]), sum(short[a:z]), flush=True)
    if args.grid:
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/("scan.exe" if os.name == "nt" else "scan")
            build(exe, "../rivers/row_scan.c")
            for k in args.band or BANDS:
                rest = scan(exe, k, args.jobs, args.out)
                print("Additional certificates needed", k, len(rest), flush=True)


if __name__ == "__main__":
    main()
