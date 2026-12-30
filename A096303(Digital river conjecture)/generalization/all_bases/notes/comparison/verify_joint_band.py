"""Joint frequency bound for the upper interval of BandScan.

Called by verify_interval_band.py --upper or --grid, using that run's list
of (denominator, radix, period) triples. There is no stored input table.
"""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from functools import cache
from math import gcd, isqrt
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_long_periods import (THETA, N, PI, MAX_PI, S, STAT, weights, trig,
                                 coefficients, tail_bounds, curve, score, upper,
                                 root_up, build, log_bounds)
from verify_interval_band import launch, price

B = 2**22
STEP = 2**18


def mesh(p):
    if p < 8:
        return 64, 128, (175, 220, 250)
    if p < 14:
        return 32, 48, (185, 235)
    return 16, 16, (185, 220)


def group(m, b, p):
    # Divide the three lowest bands by height and cofactor. For larger
    # p keep only the cofactor. Every row has its own amplitude gain.
    return ((b-B)//STEP if p < 8 else 0), (b-1)//m


@cache
def payload():
    rows = []
    for i, (w, ak, _, dk) in enumerate(weights(), 1):
        t = Q(i, N)
        a = Q(ak, STAT)
        d = 2*MAX_PI*i*Q(dk, STAT)
        keep = max(Q(0), a-t*t*trig(i)[0])
        rem = root_up(d*d+min(a, t*d)**2)/(2*PI*i)
        rows.append((w, -(-keep*STAT//1), -(-keep*STAT//(2*PI*i)), -(-rem*STAT//1)))
    return ("\n".join(" ".join(map(str, row)) for row in rows)+"\n").encode("ascii")


def evaluate(exe, p, rows, c):
    L, step, _ = mesh(p)
    assert 5 <= p < 36 and 0 < len(rows) <= 300000
    text = []
    counts = defaultdict(int)
    for m, b, ell in rows:
        assert b//ell == p and B <= b < 2*B and (b-1)%m == 0
        z, f = group(m, b, p)
        assert 0 <= z < 16 and 1 <= f <= 6
        key = z*6+f-1
        counts[key] += 1
        text.append(f"{m} {b} {key}")
    args = [L, step, p, c, len(rows), max(m for m, _, _ in rows)]
    encoded = payload()+("\n".join(text)+"\n").encode("ascii")
    data = subprocess.check_output([exe, *map(str, args)], input=encoded)
    out = {}
    for line in data.splitlines():
        key, count, *values = map(int, line.split())
        assert key in counts and counts[key] == count and key not in out
        assert len(values) == 7+4*((465*step+99)//100)
        assert 2 <= values[6] < 40
        out[key] = (values[:7], list(zip(*[iter(values[7:])]*4, strict=True)))
    assert counts.keys() == out.keys()
    return out


def combine(out, index):
    """Keep the cofactor gain even when mixing denominators in one test."""
    stat, slopes = [], []
    for key, (s, r) in out.items():
        if key//6 != index:
            continue
        factor = root_up(Q(1, key%6+1)) if key%6 else 1
        stat.append([x if j == 6 else -(-x*factor//1) for j, x in enumerate(s)])
        slopes.append(r if factor == 1 else
                      [tuple(-(-x*factor//1) for x in row) for row in r])
    assert stat and slopes
    return (tuple(map(max, zip(*stat, strict=True))),
            [tuple(map(max, zip(*parts, strict=True))) for parts in zip(*slopes, strict=True)])


def bounds(p, stat, base):
    h = p+1
    d, s, r, a, u, c, v = coefficients(1)
    delta = Q(2*h, base)
    t = root_up(Q(stat[6]-1, stat[6]))
    root = isqrt(base)

    def norm(i):
        return Q(stat[i]*h, STAT)*t

    amp = upper(min(d*p, norm(1))/root+Q("1.8")*delta, 10**5)
    slope = upper(min(s*p, norm(0))/root+250*delta, 10**4)
    rms = upper(min(r*p, norm(5))/root+250*delta, 10**4)
    mean = upper(min(a*p, norm(2))+u*Q(2*h, root))
    prim = upper(c*p+v*Q(2*h, root))
    d0, d1, j0, j1 = tail_bounds()
    assert amp < Q(".018") and slope < 1
    return amp, slope, rms, mean, prim, upper(d0+d1*h), upper(j0+j1*h)


def speed(p, base, amp, mean):
    def lw(x):
        return Q("1.5")+max(0, log_bounds(1/(PI*x))[1])

    r = isqrt(base)
    h, u, y = Q(1, 262), Q(1, 1024), Q(1, 4096)
    w = u/3+lw(h)*lw(p*u)/(PI**2*r)
    t = Q(base, base-1)*(1/h-1)*(2*y/3+lw(p*y)/(PI*r))
    assert t < 1
    z = (Q(".5")+t/(3*(1-t)))*(Q(base, base-1)*(1/h-1))**2/(12*base)
    loss = 2*w+z/p
    e = loss+(10+log_bounds(Q(base))[1])/base
    assert e < 1 and 1/(30*Q(r, p)**2) < Q(".01")
    m = Q(2*(p+1), base)+Q(p, r)*(log_bounds(Q(r, p))[1]+Q("1.82"))/PI
    m = min(m, amp+Q(1, 240)+mean/r)
    beta = m+h+z+Q(base, base-1)*loss+e/(1-e)
    assert beta < Q(".05")
    return beta


def run_length(b, ell):
    size = 1
    while (d := gcd(b, ell)) > 1:
        ell //= d
        size *= d
    return min(size, 1300)


def test(p, low, high, count, params, K):
    q, sig, n0 = price22()
    assert n0 >= count
    d, _, _, mean = params[:4]
    beta = speed(p, low, d, mean)
    r2, r3, tau = launch22()
    result = Q(1)
    assert THETA-Q(1, 240)+K/isqrt(low)+Q(260, low) < Q(".014")
    for b in (low, high):
        eta = THETA+(K+Q("5.5"))/isqrt(b)+Q(570, b)
        assert eta < Q(".020")
        w = 2*eta+Q(tau+count+100, b)
        gap = Q(".5163")-d-beta-eta-Q(r2+r3+tau+120, b)
        for t in (Q(0), Q(".0036")):
            n = max(Q(q), b*(w+t)/sig)
            assert b >= 17*n and log_bounds(1+n)[1] < Q("12.92")
            result = min(result, gap+Q(52, 3)*t-n*log_bounds(1+n)[1]/b)
    return result


@cache
def launch22():
    return launch(22, 3)


@cache
def price22():
    return price(22, False, wide=True)


def settle(p, entries, raw):
    L, step, multipliers = mesh(p)
    assert len(raw) == len(multipliers)
    blocks = defaultdict(list)
    for m, b, ell in entries:
        blocks[group(m, b, p)[0]].append((b, ell))

    results = []
    for index, pairs in sorted(blocks.items()):
        lo = min(b for b, _ in pairs)
        hi = max(b for b, _ in pairs)
        n = max(run_length(b, ell) for b, ell in pairs)
        tables = []
        params = None
        for out in raw:
            stat, values = combine(out, index)
            current = bounds(p, stat, lo)
            if params is not None:
                assert params == current
            params = current
            tables.append(curve(p, L, values, bounds=params, step=step))
        cost = score(p, tables, bounds=params, step=step, base=lo)
        margin = test(p, lo, hi, n, params, Q(cost, S))
        results.append((margin, cost, p, lo, hi, params[0], params[1]))
        assert margin > 0, (p, lo, hi, cost, margin*S//1)
    return results


def run(data, jobs):
    assert jobs > 0
    assert launch22() == (163, 737, 1310)
    assert price22() == (139264, Q(".970"), 1300)
    assert Q("4.65")*119+Q("2.8")*11 < 680
    assert (Q("1.8")*3*2**25+238)**2*119 < 2**62
    assert (238*550000)**2*119 < 2**62
    assert 1300*128**2*300000**2 < 2**63 and 3*2000000*280000**2 < 2**63
    assert 136*41*2**28 < 2**42 and 2**42*10**6 < 2**64
    rows = defaultdict(list)
    for item in data:
        m, b, ell = item
        rows[b//ell].append(item)
    assert set(rows) == set(range(5, 36))
    order = sorted(rows, key=lambda p: -len(rows[p])/p)
    results = []
    with TemporaryDirectory() as work, ThreadPoolExecutor(max_workers=jobs) as pool:
        exe = Path(work)/("joint.exe" if os.name == "nt" else "joint")
        build(exe, "joint_band.c")
        tasks = {p: [pool.submit(evaluate, exe, p, rows[p], c) for c in mesh(p)[2]]
                 for p in order}
        for p in order:
            out = settle(p, rows[p], [x.result() for x in tasks[p]])
            results.extend(out)
            print("Joint band", p, "pairs", len(rows[p]), "comparisons", len(out),
                  "minimum slack", min(out)[0]*S//1, flush=True)
    print("Joint bands", len(data), "pairs", len(results), "comparisons",
          "minimum slack", min(results)[0]*S//1, "at", min(results)[2:5],
          "maximum charge", max(r[1] for r in results),
          "amplitude", max(r[5] for r in results),
          "slope error", max(r[6] for r in results), flush=True)


if __name__ == "__main__":
    raise SystemExit("Run verify_interval_band.py --upper or --grid.")
