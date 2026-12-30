"""Checks for LongPeriods. Use --grid for the complete calculation.

No ordered phase list is used. The same 75 angle cells apply to the
universal projection bound and the simultaneous estimates for a modulus.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from functools import cache
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify_crossing_potential import log_bounds
from verify_phase_energy import (B, STAT, TOP, PI, S, build, ceil_cost,
                                 upper, root_up, weights, polys, tails,
                                 estimate, penalties, motions)
from verify_interval_band import launch
from verify_poisson_bound import check as check_poisson

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"rivers"))
from verify_middle_depth import fraction, MATCHED

END = 2**27
R = 6400
CUT = R**2
PART = CUT//64
GRID = 16
ANGLES = 75
EDGES = (1, 12, 26, 40)


def fast_bound():
    def lw(a):
        return Q("1.5")+log_bounds(1/(PI*a))[1]
    h, x, y = Q(1, 212), Q(2, 2896), Q(1, 5792)
    u = x/3+lw(h)*lw(x)/(PI**2*2896)
    v = Q(B, B-1)*(1/h-1)*(2*y/3+lw(y)/(PI*2896))
    assert v < 1
    z = (Q(".5")+v/(3*(1-v)))*(Q(B, B-1)*(1/h-1))**2/(12*B)
    loss = 2*u+z
    e = loss+(10+log_bounds(Q(B))[1])/B
    assert h+z+Q(B, B-1)*loss+e/(1-e) < Q(".0131")


def entrance():
    q, sig = MATCHED
    assert (q, sig) == (163840, Q(".966"))
    fraction(q, sig)
    assert Q(17*20, 18) > log_bounds(Q(q))[1]+4
    assert log_bounds(1+Q(END, 20))[1]+1+Q(1, 17) < 17
    for k, bounds in [(3, (163, 1007, 1850)), (4, (195, 1160, 2124))]:
        counts = [launch(i, k) for i in range(23, 27)]
        assert tuple(map(max, zip(*counts))) == bounds
        assert Q(sum(bounds)+52, B) < Q(".0163")-Q(".015")
    # Common price and displacement bounds.
    assert Q(1, 240)+Q("29.6")/2896+Q(".00045") < Q(".0133")+Q("4.5")/2896
    assert Q(1, 240)+Q(58, R)+Q(".00045") < Q(".0133")+Q("4.5")/11586
    assert Q("4.585")+Q(1, 3) < 3500*PI*Q(".00045")
    assert Q("29.6")/2896+Q(".00045")+Q(260, B) < Q(".013")
    assert Q(58, R)+Q(".00045")+Q(260, B) < Q(".013")
    assert Q("4.65")*R/(3500*PI)**2 < Q(".001")
    assert Q(".0133")+Q("4.5")/2896+Q(260, B) < Q(".017")
    # Geometry for Rf in the four-kernel comparison.
    d = Q(".015")
    u, v = Q(".581")-2*d, Q(".582")+2*d
    dl, dh = u-log_bounds(1+u)[1], v-log_bounds(1+v)[0]
    l = 1+(1-2*d)/v
    assert dl > Q(".111") and dh < Q(".135")
    assert Q(".081")-d+1-dh > Q(".92")
    for i, s in [(3, Q(".096")), (6, Q(".006"))]:
        assert (l**i-1)*s > 1 and l**(i-1)*(1+u)*s > 1+s-dl
    assert Q(".102") < dl and dh*(1+2*d)/4 < Q(".066")
    assert Q(".031408")+d < Q(".047")
    # BandEntrance (10) with k=3, C0=1.013, h=2.76/sqrt(b).
    rate = Q("1.87")*Q("1.013")/Q("2.76")
    assert Q("2.76")*2896 > 1400
    assert 18+7*Q("1.013") < 26
    r = rate/2896+Q(52, B)
    assert 3*r < Q(".003") and r+Q(99, B) < Q(".001")
    assert Q("3.047")+Q(".003")+Q(3, B) < Q("3.07")
    assert Q("2.76")+Q(B, B-1)*4*rate < Q("5.51")
    assert 2+Q(B, B-1)*(4*52+99) < 310
    best = Q(1)
    for b in (B, END):
        eta = Q(".0133")+Q("10.01")/isqrt(b)+Q(570, b)
        assert eta < Q(".017")
        w = 2*eta+Q(1850+1800, b)
        gap = Q(".5163")-Q(".0131")-Q(".021")-d-eta-Q(163+1007+1850+120, b)
        for t in [Q(0), Q(".0036")]:
            n = max(q, b*(w+t)/sig)
            assert n/b < Q(1, 20)
            best = min(best, gap+Q(52, 3)*t-n*log_bounds(1+n)[1]/b)
    assert best > Q(".005")
    print("Minimum entrance slack in millionths", best*10**6//1, flush=True)


def scalar():
    fast_bound()
    entrance()
    check_poisson()
    w = weights()
    assert sum(x[0] for x in w) < Q("1.63")*2**31
    assert sum(max(t[3] for t in w[i:]) for i in range(119))*2 < Q(".262")*STAT
    assert sum(max(t[1] for t in w[i:]) for i in range(119))*2 < Q("158.4")*STAT
    assert sum(max(t[2] for t in w[i:]) for i in range(119))*2 < Q("1.8")*STAT
    assert Q("11.70")**2 > 2*Q(".57")*120 and Q("2.08")*120 < 250
    # New numeric domains of the two C headers and the projection.
    assert CUT % 64 == 0 and 3*PART < B//4 and 5*B >= CUT
    assert 40*CUT < 2**32 and 40*CUT**2 < 2**64
    assert R*2 < 2**32 and Q(CUT)*50000+1000000 < 2**42
    assert 680*2**28*11*300000 < 2**64
    assert (Q(17, 16)*680+Q(41))*(2**28+1000) < 2**42
    assert 2**42*10**6 < 2**64
    print("Long-period scalar checks passed.", flush=True)


@cache
def payload():
    return ("\n".join(" ".join(map(str, row)) for row in weights())+"\n").encode("ascii")


def output(exe, args, data=b""):
    return subprocess.check_output([exe, *map(str, args)], input=data).decode("ascii").splitlines()


def screen(exe, i):
    lo = PART*i
    hi = lo+PART
    lines = output(exe, [1, lo, hi])
    label, *fields = lines.pop().split()
    counts = tuple(map(int, fields))
    assert label == "total" and len(counts) == 4 and counts[0] == len(lines)
    pending = [tuple(map(int, line.split())) for line in lines]
    assert all(lo <= m < hi and m%2 and 1 <= f <= 4 and
               B <= m*f+1 and (m*f+1)*f < CUT for m, f in pending)
    return counts, pending


def parse(lines, f):
    keys = set()
    rows = []
    for line in lines:
        p, n, *a = map(int, line.split())
        assert 1 <= p < 40 and p not in keys and n > 0
        assert len(a) == 7+4*ANGLES
        if f:
            assert 2 <= a[6] < 40
        keys.add(p)
        angle = tuple(zip(*[iter(a[7:])]*4, strict=True))
        rows.append((p, f, n, a[:7], angle))
    return rows


def project(exe, p):
    data = parse(output(exe, [2, p, p+1], payload()), 0)
    assert len(data) == 1 and data[0][:3] == (p, 0, GRID)
    return data[0]


def grouped(exe, f, moduli):
    data = payload()+(" ".join(map(str, moduli))+"\n").encode("ascii")
    rows = parse(output(exe, [3, f, len(moduli), max(moduli)], data), f)
    assert sum(r[2] for r in rows) == len(moduli)
    return rows


@cache
def root_inv(f):
    return root_up(Q(1, f)) if f > 1 else Q(1)


@cache
def projected_tail():
    return sum(root_up(k)*w for k, w in enumerate(polys()) if k)


def score(data, universal):
    """Four common kernel maxima and the coherent motion estimate."""
    p = min(x[0] for x in data)
    h = max(x[0] for x in data)+1
    delta = Q(2*h, B)
    c = Q("2.14")
    e0, e1, j0, j1 = tails()
    dt = upper(e0+e1*h)
    if universal:
        # No modulus data. Scale all errors by R=6400.
        scale = R
        m, ds0, eps0, bias = (a*h for a in map(Q, ("1.8", "158.4", "11.70", ".262")))
        jt = upper(j0+j1*h+2*(c*Q("1.63")+Q(h, TOP)*projected_tail())/PI)
        # estimate() already reserves 12/floor(sqrt(B)), keep that as extra slack.
        interpolation = Q(12*R, B)
    else:
        # P < i+1 on each integer band i. The maxima use 1/sqrt(f).
        scale = isqrt(B)
        def mean(index):
            return max(Q(stat[index], STAT)*(i+1)*root_up(Q(stat[6]-1, f*stat[6]))
                       for i, f, _, stat, _ in data)
        def endpoint(index):
            return max(Q(stat[index], STAT)*root_inv(f) for _, f, _, stat, _ in data)
        m, ds0, eps0, bias = mean(1), mean(0), mean(5), mean(2)
        eps0 = min(eps0, max(Q("11.70")*(i+1)*Q(stat[6]-1, stat[6])*root_inv(f)
                             for i, f, _, stat, _ in data))
        jt = upper(j0+j1*h+root_up((c+Q(h, TOP))*(c*endpoint(3)**2+
                                                    Q(h, TOP)*endpoint(4)**2))/PI)
        interpolation = 0
    d = upper(m/scale+Q("1.8")*delta, 10**5)
    ds = upper(ds0/scale+250*delta, 10**4)
    eps = upper(eps0/scale+250*delta, 10**4)
    # The unit contribution costs 2P/(pi b) in unscaled units.
    unit = delta*R/PI if universal else Q(2*h, scale)/PI
    reserve = upper(bias+unit+interpolation)
    assert d < Q(".015") and ds < 1
    assert d+Q(1, 240)+reserve/scale < Q(".021")

    table = []
    for i in range(ANGLES):
        def worst(j):
            return max(ceil_cost(Q(x[4][i][j], S)*root_inv(x[1])) for x in data)
        residual, derivative, jump, end = map(worst, range(4))
        cost = residual+ceil_cost(dt*Q(i+1, 16)*(1+Q(1, 16*p)))
        slate = [cost-x for x in penalties(Q(i, 16))]
        table.append((derivative+ceil_cost(dt), jump+ceil_cost(dt), end+ceil_cost(jt), slate))

    costs = []
    for a in range(-307, 307, 10):
        l, r = Q(a, 100), Q(min(307, a+10), 100)
        if l > Q(".082")+d and r < Q(".92"):
            continue
        if r >= Q(".92") and Q(".5") < l < Q(".92"):
            l = Q(".92")
        for motion in motions(l, r, d, ds, eps):
            price, _ = estimate(table, motion, d, eps, B, reserve, Q(0), p)
            costs.append(price)
    top = max(costs)
    bound = 58 if universal else Q("29.6")
    print("Projection" if universal else "Grouped", (p, h),
          "d, derivative, charge in millionths", d*S//1, ds*S//1, top, flush=True)
    assert top < bound*S


def checks(rows, universal):
    for lo, hi in zip(EDGES, EDGES[1:]):
        part = [x for x in rows if lo <= x[0] < hi]
        if part:
            score(part, universal)


def run(exe, jobs):
    payload()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = list(pool.map(lambda p: project(exe, p), range(1, 40)))
        assert len(rows) == 39
        checks(rows, True)
        pending = defaultdict(list)
        total = [0]*4
        for i, (counts, values) in enumerate(pool.map(lambda k: screen(exe, k), range(3, 64)), 1):
            for j, a in enumerate(counts):
                total[j] += a
            for m, f in values:
                pending[f].append(m)
            if i%10 == 0 or i == 61:
                print("Screened", i, "of 61 parts", flush=True)
        print("Pending, direct, shifted, outside period range", *total, flush=True)
        expected = 0
        for f in range(1, 5):
            first = (B-1+f-1)//f
            last = ((CUT-1)//f-1)//f
            expected += (last+1)//2-first//2
        assert sum(total) == expected
        tasks = []
        for f, values in sorted(pending.items()):
            assert values == sorted(set(values))
            print("Pending at cofactor", f, len(values), flush=True)
            for i in range(0, len(values), 6000):
                tasks.append(pool.submit(grouped, exe, f, values[i:i+6000]))
        rows = [row for task in tasks for row in task.result()]
        assert sum(row[2] for row in rows) == total[0]
        checks(rows, False)
    print("All long-period tests passed.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true")
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 10))
    args = parser.parse_args()
    if args.jobs <= 0:
        parser.error("Choose a positive number of workers.")
    scalar()
    if args.grid:
        with TemporaryDirectory() as temp:
            exe = Path(temp)/("long.exe" if os.name == "nt" else "long")
            build(exe, "long_periods.c")
            run(exe, args.jobs)


if __name__ == "__main__":
    main()
