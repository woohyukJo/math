"""Rational certificate for JumpSpectrum. Add --grid for all lattice sums."""
import argparse
from bisect import bisect_right
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import isqrt, prod
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_crossing_potential import log_bounds
from verify_frequency_grid import (
    N, S, PI, PRIMES, SQ, up, squared, denominator, build, root_upper
)
from verify_seam_variation import mass

B, K, D0, RATE, STEP = 2**25, 88, 4096, 128, 4
SMALL = PRIMES[:5]
EDGES = [D0//4]
for _ in range(46):
    EDGES.append(up(EDGES[-1]*9, 8))
# P interval, smoothing parameter, upper discrepancy in thousandths,
# upper cost in tenths. The first endpoint is deliberately weakened to three.
ROWS = (
    (3, 4, 140, 7, 555), (4, 6, 100, 9, 555), (6, 8, 90, 11, 550),
    (8, 10, 70, 13, 545), (10, 12, 70, 15, 541), (12, 16, 50, 18, 537),
    (16, 20, 45, 20, 539), (20, 24, 40, 23, 540), (24, 32, 35, 27, 550),
    (32, 40, 30, 31, 540), (40, 48, 26, 35, 533)
)
assert SMALL == (3, 5, 7, 11, 13) and N == D0


def classes():
    groups = {}
    for r in range(1, 7):
        for j in range(min(len(SMALL), r)+1):
            for kept in combinations(SMALL, j):
                ps = kept+PRIMES[5:5+r-j]
                lower = 2**(r-1)*prod(Q(p, p-1) for p in kept)
                if lower > 48 or prod(ps) > 2**26:
                    continue
                # (divisor, radical, number of primes used).
                items = [(1, 1, 0)]
                for p in ps:
                    for g, rad, used in items[:]:
                        u = g*p
                        while u <= N and prod(ps)*u//(rad*p) <= 2**26:
                            items.append((u, rad*p, used+1))
                            u *= p
                groups[ps] = lower, [
                    (g, sum(1 << h for h, p in enumerate(SMALL) if p in kept and g % p)
                     & (masks(g)-1), max(0, r-used-1))
                    for g, rad, used in items]
    return groups


def masks(g):
    return next(m for u, m in ((11, 32), (21, 16), (49, 8), (81, 4), (143, 2), (N, 1))
                if g <= u)


@cache
def fixed(g):
    for p in SMALL:
        while g % p == 0:
            g //= p
    return g == 1


def weights():
    vals = [0]+[squared(k, K, 96) for k in range(1, N+1)]
    env = vals[:]
    for i in range(N-1, 0,-1):
        env[i] = max(env[i+1], env[i])
    return vals, env


def encode(g, tables):
    values = tables[0] if fixed(g) else tables[1]
    result = []
    for j in range(1, N//g+1):
        k = g*j
        w = up(values[k]*100000, 314159*j*2**15)
        v = up(w*2**28, isqrt(k*2**56))
        result.append(f"{w} {v}")
    return "\n".join(result).encode("ascii")


def compute(gs, jobs, exe):
    table = weights()
    r, cnt = D0//4, 0
    while r < 48*D0:
        r, cnt = up(r*(RATE+1), RATE), cnt+1
    assert cnt == 668
    inputs = {g: encode(g, table) for g in gs}
    values = {g: [0]*(masks(g)*47*24*6) for g in gs}
    tasks = []
    for g in gs:
        parts = 30 if g <= 3 else 10 if g <= 7 else 5 if g <= 19 else 2 if g <= 41 else 1
        for j in range(parts):
            tasks.append((g, j*cnt//parts, (j+1)*cnt//parts))

    def scan(task):
        g, start, end = task
        args = [exe, *map(str, (g, N, RATE, STEP, start, end, masks(g)))]
        out = list(map(int, subprocess.check_output(args, input=inputs[g]).split()))
        assert out[:4] == [g, start, end, masks(g)] and len(out) == len(values[g])+4
        return g, out[4:]

    print("Divisors, pieces and workers", len(gs), len(tasks), jobs, flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(scan, t) for t in tasks]
        for j, job in enumerate(as_completed(futures), 1):
            g, out = job.result()
            values[g] = list(map(max, values[g], out))
            if j % 50 == 0:
                print(j, "pieces passed", flush=True)
    return values


def enclosure(groups, values):
    # Every added divisor term is rounded upward before summing.
    @cache
    def entry(g, mask, left, right):
        assert 0 <= left <= right < 47 and 0 <= mask < masks(g)
        v = values[g]
        block = [v[144*i:144*(i+1)] for i in range(47*mask+left, 47*mask+right+1)]
        root = isqrt(g*SQ**2)
        return [up(max(z)*SQ**2, 2**19*root) for z in zip(*block, strict=True)]

    def for_interval(lo, hi, c):
        top = bisect_right(EDGES, D0*hi*(1+Q(1, RATE)+Q(4, D0))/c)-1
        @cache
        def begin(g, power):
            ratio = max(2**power, Q(lo, g) if fixed(g) else Q(0))
            return bisect_right(EDGES, D0*ratio/c)-1
        opts = []
        for lower, terms in groups.values():
            if lower > hi:
                continue
            pieces = [entry(g, m, begin(g, power), top) for g, m, power in terms]
            opts.append([sum(v) for v in zip(*pieces, strict=True)])
        return [Q(max(v), SQ) for v in zip(*opts, strict=True)]
    return for_interval

HALF = Q(1, 2)
SPATIAL = ((180, 148), (150, 156), (140, 161), (125, 166), (100, 180), (90, 188))


def space_cost(m):
    return next((Q(f, 100) for lo, f in SPATIAL if m >= lo), Q(2))


@cache
def exp_interval(t):
    assert 0 <= t <= 2
    x = s = t
    for i in range(2, 10):
        x = x*t/i
        s += x
    return s, s+x*t/10/(1-t/11)


def durations():
    assert Q("1.4")*Q(".865")-Q(1, 8) > 1
    for i in range(90, 308):
        q = space_cost(i)
        for j in range(200):
            x = Q(j, 200)
            v = Q("1.547")+Q(i+1, 100)-(x if j <= 196 else 0)
            w = Q(".465")+Q(i, 100)-x-Q(".005")
            t = Q(".99")*q/v
            low, high = exp_interval(t)
            y = t+(w-1)*(low if w >= 1 else high)+exp_interval(max(0, t+x-1))[0]
            assert y > 1, (i, j)


def reciprocal(a, b, d):
    if not (a > HALF+d or b<-Q("1.5")-d):
        return Q(2)
    m = a-HALF-d if a > 0 else -b-Q("1.5")-d
    l = max(-a, b)+1+d
    j = Q("4.125") if a > 0 else Q("1.125")
    w = 2*d/(m*(m+1))
    if l*w >= 1:
        return Q(2)
    return min(Q(2), (1+2*d/m+j*w)/(1-l*w))


def variations(a, b, d, ratio):
    if a <= -HALF-d:
        m = Q("1.5")-a+d
        r = (1-a+d)/(1+HALF/m)
        s = Q(1, 8)*(1+1/m)/(1+HALF/m)
        l = max(0, min(Q(1), Q("1.5")+b+d))
        yield ((1+ratio)*r-1+l*l,
               (1+ratio)*s+ratio+(Q(".25")+4*d if l else 2*d),
               ratio+(4*d if l else 0))
    if b >= -HALF-d and a <= HALF+d:
        v = HALF+d-max(a,-HALF-d)
        yield 1+(v*v if v <= 1 else 2*v-1), Q("2.25")+4*d, 1+4*d
    if b >= HALF-d:
        m = b+HALF+d
        r = ratio if a > Q("1.5")+d else Q(1)
        return_end = r if a > Q("1.5")+d else Q(2)
        yield (1+(1+r)*(b+d)/(1+HALF/m),
               return_end+2*d+(1+r)*Q(1, 8)*(1+1/m)/(1+HALF/m), r)


def arc(i, d, table):
    a, b = Q(i, 100), Q(i+1, 100)
    if a > Q(".082")+d and b < Q(".937"):
        return Q(0)
    H = max(abs(a+HALF), abs(b+HALF))+1+d
    q = min(space_cost(-i-1), reciprocal(a, b, d))
    opts = []
    for c, values in table.items():
        idx = -(-(8*H/c)//1)-1
        if idx >= 24:
            continue
        F, L, L0, J, Z1, Z2 = values[idx*6:idx*6+6]
        jump = L0+2*c*(Z1 if c < 2 else Z2)+Q(".33")
        L += Q(".33")
        ratio = min(Q(1), jump/L)
        r = c*(F+Q(".09"))+Q(12, isqrt(B))
        k = L/(2*PI*c)
        j0 = J/PI+Q(".025")+Q(".12")
        choices = []
        for v, e, j in variations(a, b, d, ratio):
            choices.append(min(2*r+k*(2*v+e+j), q*r+k*(q*(v+j)+e+j)))
        opts.append(max(choices)+j0+H/3)
    return min(opts)


def check_grid(groups, values):
    interval = enclosure(groups, values)
    valid = True
    for p, top, h, md, cap in ROWS:
        d = Q(md, 1000)
        table = {c:interval(p, top, c) for c in map(lambda i: Q(i, 16), range(22, 49))}
        upper, at = max((arc(i, d, table), i) for i in range(-308, 308))
        print("P lower, cost cell and charge ceiling in millionths", p, at,
              -(-upper*10**6//1), flush=True)
        valid &= upper < Q(cap, 10)
    assert valid, "At least one charge exceeds the table."

def mask_checks():
    # Check the independent Python encoding against directly excluded
    # factors at each pattern, without reproducing the C transform.
    for ps, (_, terms) in classes().items():
        for g, mask, _ in terms:
            n = masks(g)
            active = [p for h, p in enumerate(SMALL)
                      if 1 << h < n and p in ps and g % p]
            for i in range(n):
                j = prod(p for h, p in enumerate(SMALL) if i & (1 << h))
                assert (i & mask == 0) == all(j % p for p in active)
                assert not mask or (mask & -mask) < n
            assert 0 <= mask < n


def scalar():
    mask_checks()
    maxima = []
    for r in range(1, 7):
        total, euler = denominator(r, 6*N)
        one = prod(Q(p, p-1) for p in PRIMES[:r])
        mixed = prod(1+Q("1.415")/(p-1) for p in PRIMES[:r])
        mixed /= Q(isqrt(2**(r-1)*S*S), S)
        a = 16*isqrt(N)*euler/(3*PI)
        a += (Q("5.4")*root_upper(6)*min(mixed, one)+Q("4.83")*one)/PI
        maxima.append((a, total/PI))
    a, f = (max(v)*Q(K*K, N*N) for v in zip(*maxima))
    assert 2*a/3+3*f < Q(".09") and 8*a/3+9*f < Q(".33")
    assert Q(3*8192, 1)/PI < 5800*Q(11, 8) < 8192
    assert Q("6.01")+2*log_bounds(Q(8192))[1] < 25
    assert (25*Q(K*K, 2*N*N)+Q(2*K*K, N*isqrt(N)))/PI**2 < Q(".025")
    # Logarithms in the C grid, measured in units of 2^(-17).
    s = 2**17
    lo, hi = log_bounds(Q(2))
    assert 90852 < s*lo and s*hi < 90853
    assert Q(2*s, 1024)+1023+31 < 1450
    assert SQ == 2**40 and Q(1, 9)+Q(6, 9*isqrt(B)) < Q(".12")
    for p, top, smoothing, md, cap in ROWS:
        assert 1/(smoothing*PI)+top*mass(smoothing)/isqrt(B) < Q(md, 1000)
        assert Q(cap, 10*isqrt(B))+Q(250, B) < Q(".011")
    durations()
    print("Full means, tails, spatial durations and error budgets passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="recompute the six integer bounds")
    parser.add_argument("--masks", action="store_true", help="run the C exclusion tests alone")
    parser.add_argument("--jobs", type=int, default=min(14, os.cpu_count() or 1))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    if args.jobs < 1:
        parser.error("Use a positive worker count.")
    scalar()
    if args.grid or args.masks:
        groups = classes()
        gs = sorted({g for _, terms in groups.values() for g, _, _ in terms})
        assert len(groups) == 122 and len(gs) == 326
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/("jump.exe" if os.name == "nt" else "jump")
            build(exe,"jump_spectrum.c")
            assert subprocess.check_output([exe]).strip() == b"1365 masks passed"
            print("All exclusion masks passed.", flush=True)
            if not args.grid:
                return
            values = compute(gs, args.jobs, exe)
        check_grid(groups, values)


if __name__ == "__main__":
    main()
