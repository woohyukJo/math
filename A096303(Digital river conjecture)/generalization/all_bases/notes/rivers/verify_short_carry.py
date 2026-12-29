"""Check the block costs and integer barriers for FiveSteps."""
import argparse
from bisect import bisect_left
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_frequency_grid import build

# Radix, least representative of the negative stable cycle, common coefficient
CASES = (
    (11, 2, 1), (13, 4, 0), (15, 2, 0), (16, 5, 0), (18, 3, 0),
    (19, 6, 0), (20, 1, 2), (21, 4, 1), (22, 3, 0), (22, 9, 0),
    (23, 2, 1), (24, 1, 1), (24, 5, 1), (25, 8, -1), (26, 1, 1),
    (26, 5, 0), (27, 2, 1), (28, 3, 1), (28, 9, -1), (29, 4, -1),
    (29, 12, 0), (31, 2, 0), (31, 6, 0), (31, 10, -1), (31, 14, 1),
)
UNIT = 10**8
WEIGHTS = (Q(".75"), Q(".82"), Q(".90"), Q(".948"))
DEPTH = 8


def ceiling(x):
    return -(-x // 1)


def cycles(b):
    D = b-1
    seen = set()
    for x in range(D & -D, D, D & -D):
        if x in seen:
            continue
        y, n = x, 0
        while y not in seen:
            seen.add(y)
            n += 1
            y = 2*y % D
        assert y == x
        yield x, n


@cache
def parameters(b, k):
    r = Q(b-1, b)
    L = (1-r**b)/(1-r)
    R = r**(-2*(b-1))
    error = 1/((L-1)*(L**2-1))
    # Any cap and plateau width satisfying both size checks suffice.
    cap = ceiling(UNIT*L**(k-1)*r**(-ceiling(Q(62*b, 100)))*Q(103, 100))
    w = k*(b-1)
    while r**(k*(b-1)-w-1) < (1+R)*cap/UNIT:
        w += 1
    assert 0 < w < b**k and r**(w-b**k) >= 1+R
    return r, L, error, w, cap


def request(b, x, rev):
    k = 3 if rev or b > 16 else 4
    return b, x, rev, k, *parameters(b, k)[-2:]


@cache
def prefixes(b):
    # M(j), j <= b^3+b+2, as integers with a common denominator.
    den = b**(3*b)
    digits = [0]*(b**3+b+2)
    for i in range(1, len(digits)):
        digits[i] = digits[i//b]+i % b
    numer = [(b-1)**i*b**(3*b-i) for i in range(3*b+1)]
    return list(accumulate((numer[i] for i in digits), initial=0))


def reverse_gap(b, A, reward, allowance=1):
    assert allowance in (1, b)
    r, L, eps, _, cap = parameters(b, 3)
    assert 0 < reward <= cap
    C = Q(reward, UNIT)
    S = prefixes(b)
    alpha = r**A * L**2 / C
    common = (1-eps).denominator * alpha.denominator
    v, w = int((1-eps)*common), int(alpha*common)
    worst = None
    for j in range(b*b, b**3):
        gain = v*S[975*j//1000] - common*S[(j+2+b-1)//b] - w*S[j+1+allowance]
        assert gain > 0, (b, A, reward, j)
        gap = (10**6*gain)//(common*S[j])
        worst = gap if worst is None else min(gap, worst)
    return worst


class Grid:
    def __init__(self, b, z, gap=5, excess=2, order=3):
        p, q = z.numerator, z.denominator
        self.b = b
        self.w = [p**i*q**(b-1-i) for i in range(b)]
        self.s = list(accumulate(self.w, initial=0))
        self.l = self.s[-1]
        self.powers = [self.l**j for j in range(DEPTH+1)]
        L = Q(self.l, q**(b-1))
        higher = b*b//2-(b+2)//3-gap
        assert higher > 0 and L*z**higher < 1
        self.factor = max(1, L*z**gap)/z**excess
        assert 1 <= order <= DEPTH
        self.order = order

    def mass(self, i):
        if i == self.b**DEPTH:
            return self.powers[DEPTH]
        value = 0
        for k in range(DEPTH):
            i, digit = divmod(i, self.b)
            value = self.s[digit]*self.powers[k]+self.w[digit]*value
        assert not i
        return value

    def upper(self, x, step):
        weight = self.powers[DEPTH-self.order]
        for _ in range(self.order):
            step, a = divmod(step, self.b)
            weight *= self.w[a]
        y = self.mass(x) + ceiling(weight*self.factor)
        if y >= self.powers[DEPTH]:
            return self.b**DEPTH
        start, goal = 0, y
        for j in reversed(range(DEPTH)):
            width = self.powers[j]
            a = bisect_left(self.s, (y+width-1)//width)-1
            assert 0 <= a < self.b
            start = start*self.b+a
            y = (y-self.s[a]*width+self.w[a]-1)//self.w[a]
        assert self.mass(start) < goal <= self.mass(start+1)
        return start+1


@cache
def first_cells(b):
    grids = [Grid(b, z) for z in WEIGHTS]
    x = b**(DEPTH-1)
    for step in range(2*b*b):
        x = min(g.upper(x, step) for g in grids)
    assert x < b**DEPTH
    return x*10**6 // b**DEPTH


def run(exe, rows, jobs):
    def part(i):
        vals = rows[i::jobs]
        data = "".join(" ".join(map(str, v))+"\n" for v in vals).encode("ascii")
        raw = subprocess.check_output([exe], input=data).splitlines()
        assert len(raw) == len(vals)
        return [tuple(map(int, line.split())) for line in raw]
    out = [None]*len(rows)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i, data in enumerate(pool.map(part, range(jobs))):
            out[i::jobs] = data
    return out


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Choose at least one worker.")
    labels = {(b, x): n for b in range(11, 32) for x, n in cycles(b)}
    chosen = {(b, x) for b, x, _ in CASES}
    assert len(chosen) == len(CASES) and chosen <= labels.keys()
    complete = [b for b in range(11, 32) if all((b, x) in chosen for x, _ in cycles(b))]
    print("Cycles and full bases", len(CASES), len(labels), complete, flush=True)
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        graphs = folder/("graphs.exe" if os.name == "nt" else "graphs")
        words = folder/("words.exe" if os.name == "nt" else "words")
        build(graphs, "block_potentials.c")
        build(words, "../rivers/short_carry.c")
        req = [request(b, x, rev) for b, x, _ in CASES for rev in (0, 1)]
        edges = run(graphs, req, args.jobs)
        small = run(words, CASES, args.jobs)
    delta, slack, endpoint = [], [], []
    for (b, x, A), row, f, v in zip(CASES, small, edges[::2], edges[1::2], strict=True):
        n = labels[b, x]
        assert len(row) == 7 and row[:4] == (b, x, n, A)
        for sign, val in enumerate((f, v)):
            expect = request(b, x, sign)
            assert len(val) == 7 and val[:5] == (b, x, n, sign, expect[3])
            assert 0 < val[5] <= expect[5] and val[6] > 0
        r, L, error, _, _ = parameters(b, f[4])
        g = max(j for j in range(b+1) if (1-error)*f[5]*r**j > UNIT*L**(f[4]-1))
        # The strict estimate excludes speed b at g and below.
        assert g+1-A >= 5, (b, x, g+1, A)
        delta.append(g+1-A)
        slack.append(reverse_gap(b, A, v[5]))
        if g+1-A >= 6:
            z = Q(7, 9)
            assert z**6/(1-z) < 1 and z**(-2)+z**b < 1+z
        else:
            endpoint.append(first_cells(b))
    print("Minimum speed gap and reverse margin in millionths", min(delta), min(slack))
    print("Largest refined endpoint in millionths", max(endpoint, default=0))
    print("Reverse intervals, exact refinements", sum(s[4] for s in small),
          sum(s[5] for s in small))
    print("Potential edges", sum(t[-1] for t in edges))


if __name__ == "__main__":
    main()
