"""Interval inequalities in ClippedFrequencies, with an optional full C sweep."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from functools import cache
from math import isqrt, prod
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_crossing_potential import log_bounds
from verify_frequency_grid import (
    PRIMES, S, N, D, SQ, SCALE, PI, root_upper, denominator, up, envelope, build
)
from verify_seam_variation import branch_bounds, directed, mass

B = 2**26
K, W, L = 104, Q("1.74"), Q("7.3")
TOP = 2**27
RATE, STEP = 96, 8
ANGLES = tuple(Q(i, 8) for i in (6, 8, 9, 10, 11, 12, 13, 14, 15, 16))
SLOPES = sorted(set([Q(i, 8) for i in range(8, 33)]+[Q("1.49"), Q("1.99")]))
# P limits, smoothing parameter for the full mean, error in thousandths,
# ceiling for the charge in tenths.
ROWS = (
    (1, 2, 280, 4, 760),
    (2, 4, 171, 6, 775),
    (4, 8, 108, 9, 775),
    (8, 16, 69, 14, 760),
    (16, 24, 51, 18, 740),
    (24, 32, 42, 22, 745),
    (32, 48, 33, 28, 720),
    (48, 64, 27, 34, 730),
    (64, 128, 17, 53, 740),
)


def groups():
    result = {}
    for keep in (1, 3, 5, 15, 7, 21, 35, 105):
        ps = [p for p in PRIMES if p > 7 or keep % p == 0]
        assert len(ps) >= 9
        for r in range(1, 10):
            sel = ps[:r]
            if prod(sel) > TOP:
                break
            if any(keep%p==0 and p not in sel for p in (3, 5, 7)):
                continue
            items = [(1, 0, 1)]
            for p in sel:
                for g, j, rad in items[:]:
                    h = g*p
                    while h <= N:
                        items.append((h, j+1, rad*p))
                        h *= p
            result[keep, r] = [
                (g, prod(p for p in (3, 5, 7) if keep % p == 0 and g % p), max(0, r-j-1))
                for g, j, rad in items if prod(sel)*g//rad <= TOP
            ]
    return result


def compute(pairs, jobs, exe, weights):
    encoded = {
        g: " ".join(str(up(weights[g*j]*100000, 2**11*314159*j))
                    for j in range(1, N//g+1)).encode("ascii")
        for g in {g for g, mask in pairs}
    }
    tasks = []
    for g, mask in pairs:
        r, n = D//4, 0
        while r < 128*D:
            r = up(r*(RATE+1), RATE)
            n += 1
        assert r >= 128*D
        parts = 1 if g > 40 else 2 if g > 10 else 4 if g > 2 else 16
        for i in range(parts):
            tasks.append((g, mask, i*n//parts, (i+1)*n//parts))

    def sample(task):
        g, mask, lo, hi = task
        args = [exe, *map(str, [g, RATE, STEP, mask, lo, hi])]
        values = list(map(int, subprocess.check_output(args, input=encoded[g]).split()))
        assert values[:4] == list(task) and len(values) == 4+10*20
        return (g, mask), values[4:]

    tasks.sort(key=lambda u: -(u[3]-u[2])*N//u[0])
    print("divisor and mask pairs, jobs, workers", len(pairs), len(tasks), jobs, flush=True)
    maxima = {key: [0]*200 for key in pairs}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for job in as_completed([pool.submit(sample, t) for t in tasks]):
            key, values = job.result()
            maxima[key] = list(map(max, maxima[key], values))
    return maxima

def stable(g):
    for p in (3, 5, 7):
        while g % p == 0:
            g //= p
    return g == 1


def index(x):
    # Exact floor(log2(4x)), x >= 1/4.
    return min(9, (4*x.numerator//x.denominator).bit_length()-1)


def norms(families, data, lo, hi, c):
    @cache
    def contribution(g, mask, exponent):
        lower = Q(2**exponent)
        if stable(g):
            lower = max(lower, Q(lo, g))
        i = index(lower/c)
        k = index(Q("1.012")*hi/c)
        assert 0 <= i <= k <= 9
        vector = data[g, mask]
        root = isqrt(g*SQ*SQ)
        values = []
        for j in range(20):
            z = max(vector[20*d+j] for d in range(i, k+1))
            values.append(up(z*SQ**2, SCALE*root))
        return values

    totals = []
    for (_, count), items in families.items():
        if 2**(count-1) >= hi:
            continue
        pieces = [contribution(*item) for item in items]
        totals.append([sum(u) for u in zip(*pieces, strict=True)])
    return [Q(max(u), SQ)+(Q(".40") if j % 2 else Q(".11"))
            for j, u in enumerate(zip(*totals, strict=True))]


def worst(families, data, lo, hi, delta):
    size = up(17400, lo)
    assert size >= 128
    fixed = (Q("6.01")+2*log_bounds(Q(size))[1])*W/PI+Q(".2")
    vtab = {c: norms(families, data, lo, hi, c) for c in SLOPES}
    result = []
    for i in range(-427, 427):
        a, b = Q(i, 100), Q(i+1, 100)
        H = max(abs(a+Q(1, 2)), abs(b+Q(1, 2)))+1+delta
        assert H <= 6
        v, e, j = branch_bounds(a, b, delta)
        q = directed(a, b, delta)
        values = []
        for c in SLOPES:
            if 2*c < H:
                continue
            ix = next(k for k, t in enumerate(ANGLES) if t*c >= H)
            x, y = vtab[c][ix*2:ix*2+2]
            gamma = y/(2*PI*c)+Q(".003")
            rate = c*x+Q(".005")
            fee = 2*rate+gamma*(2*v+j+e)
            if q is not None:
                fee = min(fee, q*rate+gamma*(q*(v+j)+e+j))
            charge = fee+fixed+H*L/(c*PI)+H/3
            values.append((charge, c))
        result.append((*min(values), i))
    return max(result)


def summarize(data):
    families = groups()
    for lo, hi, h, d, cap in ROWS:
        actual, c, i = worst(families, data, lo, hi, Q(d, 1000))
        print("P lower, arc, slope, charge rounded up in thousandths",
              lo, i, c, -(-actual*1000//1), flush=True)
        assert actual < Q(cap, 10), lo


def estimates():
    assert D == N == 4096 and SQ == 2**40 and SCALE == 2**20
    assert (1+Q(1, RATE)+Q(4, D))*Q(".988") < 1
    assert 1+Q(1, RATE)+Q(4, D) < Q("1.012")
    assert prod(PRIMES[:10]) > TOP
    # Tail by the interval count of VariationAverage.
    maxima = []
    for r in range(1, 10):
        total, euler = denominator(r, 6*N)
        one = prod(Q(p, p-1) for p in PRIMES[:r])
        mixed = prod(1+Q("1.415")/(p-1) for p in PRIMES[:r])
        mixed /= Q(isqrt(2**(r-1)*S*S), S)
        a = 16*isqrt(N)*euler/(3*PI)
        a += (Q("5.4")*root_upper(6)*min(mixed, one)+Q("4.83")*one)/PI
        maxima.append((a, total/PI))
    a, f = (max(v)*Q(K*K, N*N) for v in zip(*maxima))
    assert 2*a/3+2*f < Q(".11") and 8*a/3+6*f < Q(".40")
    # Time weights, endpoint bounds and conversion back to height.
    n = isqrt(B)//3
    assert n >= 2730 and Q(3*11586*(n+1), 2*n) < 17400
    assert Q(1, 9)+Q(6, 36*isqrt(B))+Q(220, isqrt(B))+2*W/n < Q(".2")
    assert Q(128**2*4*K*K, isqrt(B)**3)/PI+Q(12, isqrt(B)) < Q(".005")
    assert Q(20*K, B)+L/n < Q(".003")
    for lo, hi, h, d, cap in ROWS:
        assert 1/(h*PI)+hi*mass(h)/isqrt(B) < Q(d, 1000)
        assert Q(cap, 10*isqrt(B))+Q(250, B) < Q(".010")
    print("ClippedFrequencies: tails, means and scalar errors passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="run the integer lattice calculation")
    parser.add_argument("--jobs", type=int, default=min(14, os.cpu_count() or 1))
    args = parser.parse_args()
    estimates()
    if args.grid:
        pairs = sorted({(g, m) for group in groups().values() for g, m, _ in group})
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/("clip.exe" if os.name == "nt" else "clip")
            build(exe, "clipped_frequencies.c")
            data = compute(pairs, args.jobs, exe, envelope(K, 84, W, L))
            summarize(data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
