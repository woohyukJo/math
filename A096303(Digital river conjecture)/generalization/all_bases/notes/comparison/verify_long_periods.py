"""Checks for LongPeriods. Use --grid for the complete calculation.

No ordered phase list is used. The same 75 angle cells apply to the
universal projection bound and the simultaneous estimates for a modulus.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt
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
R = 4096
CUT = R**2
PART = B//16
GRID = 16
ANGLES = 75
EDGES = (1, 6, 14, 26, 40)
PRICE = Q('41.5')
NEAR = Q('.4')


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
    # The price is common to both kernel estimates.
    assert Q(29, isqrt(B)) < PRICE/R
    assert Q("4.585")+Q(1, 3) < 3500*PI*Q(".00045")
    assert PRICE/R+Q(".00045")+Q(260, B) < Q(".013")
    assert Q("4.65")*11586/(3500*PI)**2 < Q(".001")
    assert Q(1, 240)+Q(".00045")+PRICE/R+Q(260, B) < Q(".017")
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
    for b in (B, CUT, END):
        eta = Q(1, 240)+Q(".00045")+PRICE/max(R, isqrt(b))+Q("5.51")/isqrt(b)+Q(570, b)
        assert eta < Q(".017")
        w = 2*eta+Q(1850+1800, b)
        gap = Q(".5163")-Q(".0131")-Q(".021")-d-eta-Q(163+1007+1850+120, b)
        for t in [Q(0), Q(".0036")]:
            n = max(q, b*(w+t)/sig)
            assert n/b < Q(1, 20)
            best = min(best, gap+Q(52, 3)*t-n*log_bounds(1+n)[1]/b)
    assert best > Q(".005")
    print("Minimum entrance slack in millionths", best*10**6//1, flush=True)


def envelope(a):
    return [max(a[i:]) for i in range(len(a))]


@cache
def coefficients():
    """Keep the oscillating polynomials and taper only the mean."""
    payload = []
    slope, amplitude, remainder, primitive = [], [], [], []
    for i, (w, ak, _, dk) in enumerate(weights(), 1):
        x = Q(i, 120)
        # sin(pi*x) from below on the nearer half of the interval.
        z = PI*min(x, 1-x)
        low = sum((-1)**k*z**(2*k+1)/factorial(2*k+1) for k in range(12))
        low = Q(low*10**10//1, 10**10)
        assert low > 0
        a = Q(ak, STAT)
        d = 2*Q("3.14160")*i*Q(dk, STAT)
        v = max(Q(0), a-2*x*x*low)
        h = root_up(d*d+min(a, 2*x*d)**2)/(PI*i)
        slope.append(v)
        amplitude.append(v/(PI*i))
        remainder.append(h)
        primitive.append(h/(2*PI*i))
        payload.append((w, -(-v*STAT//1), -(-v*STAT//(2*PI*i)), -(-h*STAT//2)))

    def quadratic(a):
        return root_up(sum(a)*max(g*sum(a[g-1::g]) for g in range(1, 120, 2)))
    assert 2*sum(envelope(slope)) < Q("100.3")
    assert 2*sum(s*s for s in envelope(slope)) < Q("9.27")**2
    assert sum(envelope(amplitude)) < Q("1.425")
    assert sum(envelope(remainder)) < Q(".37")
    assert quadratic(remainder) < Q(".262")
    assert sum(envelope(primitive)) < Q(".00093")
    return payload


def scalar():
    fast_bound()
    entrance()
    check_poisson()
    w = coefficients()
    assert sum(x[0] for x in w) < Q("1.63")*2**31
    assert 2*B == CUT and 16*PART == B
    assert 40*CUT < 2**32 and 40*CUT**2 < 2**64
    assert Q(CUT)*50000+1000000 < 2**42
    assert 680*2**28*11*300000 < 2**64
    assert (Q(17, 16)*680+Q(41))*(2**28+1000) < 2**42
    assert 2**42*10**6 < 2**64
    assert R*1024*2 == B and 11586**2 > END
    assert TOP-Q("4.65")*119 > Q("2.10")*11
    print("Long-period scalar checks passed.", flush=True)


@cache
def payload():
    return ("\n".join(" ".join(map(str, row)) for row in coefficients())+"\n").encode("ascii")


def output(exe, args, data=b""):
    return subprocess.check_output([exe, *map(str, args)], input=data).decode("ascii").splitlines()


def screen(exe, i):
    lo = B-1+PART*i
    hi = lo+PART
    lines = output(exe, [1, lo, hi])
    label, *fields = lines.pop().split()
    counts = tuple(map(int, fields))
    assert label == "total" and len(counts) == 4 and counts[0] == len(lines)
    pending = list(map(int, lines))
    assert all(lo <= m < hi and m%2 and B <= m+1 < CUT for m in pending)
    assert sum(counts) == PART//2
    return counts, pending


def parse(lines, universal):
    keys = set()
    rows = []
    for line in lines:
        p, n, *a = map(int, line.split())
        assert 1 <= p < 40 and p not in keys and n > 0
        assert len(a) == 7+4*ANGLES
        if not universal:
            assert 2 <= a[6] < 40
        keys.add(p)
        angle = tuple(zip(*[iter(a[7:])]*4, strict=True))
        rows.append((p, n, a[:7], angle))
    return rows


def project(exe, p):
    data = parse(output(exe, [2, p, p+1], payload()), True)
    assert len(data) == 1 and data[0][:2] == (p, GRID)
    return data[0]


def grouped(exe, moduli):
    data = payload()+(" ".join(map(str, moduli))+"\n").encode("ascii")
    rows = parse(output(exe, [3, len(moduli), max(moduli)], data), False)
    assert sum(r[1] for r in rows) == len(moduli)
    return rows


@cache
def projected_tail():
    return sum(root_up(k)*w for k, w in enumerate(polys()) if k)


def score(data, universal):
    """Add the mean primitive on the same 75 slope intervals."""
    p = min(x[0] for x in data)
    h = max(x[0] for x in data)+1
    delta = Q(2*h, B)
    c = Q("2.14")
    e0, e1, j0, j1 = tails()
    dt = upper(e0+e1*h)
    m, ds0, eps0, bias = (a*(h-1) for a in map(Q, ("1.425", "100.3", "9.27", ".262")))
    if universal:
        scale = R
        jt = upper(j0+j1*h+2*(c*Q("1.63")+Q(h, TOP)*projected_tail())/PI)
    else:
        scale = isqrt(B)

        def mean(index):
            return max(Q(stat[index], STAT)*(i+1)*root_up(Q(stat[6]-1, stat[6]))
                       for i, _, stat, _ in data)

        def endpoint(index):
            return max(Q(x[2][index], STAT) for x in data)

        m, ds0 = min(m, mean(1)), min(ds0, mean(0))
        eps0, bias = min(eps0, mean(5)), min(bias, mean(2))
        jt = upper(j0+j1*h+root_up((c+Q(h, TOP))*(c*endpoint(3)**2+
                                                   Q(h, TOP)*endpoint(4)**2))/PI)
    d = upper(m/scale+Q("1.8")*delta, 10**5)
    ds = upper(ds0/scale+250*delta, 10**4)
    eps = upper(eps0/scale+250*delta, 10**4)
    # E*2P/b <= P/1024 on both branches.
    amp = upper(bias+Q(".37")*h/1024)
    prim = upper(Q(".00093")*(h-1+Q(h, 1024)))
    assert d < Q(".015") and ds < 1
    assert d+Q(1, 240)+amp/scale < Q(".021")

    table = []
    for i in range(ANGLES):
        residual, derivative, jump, end = map(max, zip(*(x[3][i] for x in data), strict=True))
        a = Q(i, 16)
        z = Q(i+1, 16)*(1+Q(1, 16*p))
        den = prim/max(NEAR, a)**2
        edge = max(NEAR, a-Q(1, 2))
        cost = residual+ceil_cost((dt+den)*z+amp*max(0, 1-a*a/NEAR**2))
        slate = [cost-x for x in penalties(a)]
        table.append((derivative+ceil_cost(dt+den),
                      jump+ceil_cost(dt+prim*min(2/NEAR, 1/edge**2)),
                      end+ceil_cost(jt+2*prim/max(NEAR, a)), slate))

    costs = []
    for a in range(-307, 307, 10):
        l, r = Q(a, 100), Q(min(307, a+10), 100)
        if l > Q(".082")+d and r < Q(".92"):
            continue
        if r >= Q(".92") and Q(".5") < l < Q(".92"):
            l = Q(".92")
        for motion in motions(l, r, d, ds, eps):
            # Interpolation: 12 E/b <= 12/2048. Keep the shared reserve as well.
            price, _ = estimate(table, motion, d, eps, B, Q(12, 2048), Q(0), p)
            costs.append(price)
    top = max(costs)
    bound = PRICE if universal else 29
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
        pending = []
        total = [0]*4
        for counts, values in pool.map(lambda k: screen(exe, k), range(16)):
            for j, a in enumerate(counts):
                total[j] += a
            pending.extend(values)
        print("Pending, direct, shifted, outside period range", *total, flush=True)
        assert pending == sorted(set(pending))
        assert sum(total) == B//2
        tasks = [pool.submit(grouped, exe, pending[i:i+6000]) for i in range(0, len(pending), 6000)]
        rows = [row for task in tasks for row in task.result()]
        assert sum(row[1] for row in rows) == total[0]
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
