"""Join the exact certificate outputs for the radix band.

Usage: python verify_radix_band.py ordered.txt unit.txt phase-executable
Read RadixBand.md for how the files are obtained.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"comparison"))
from verify_ordered_charge import cycles


def orbits(b, l):
    u = l
    while gcd(u, b) != 1:
        u //= gcd(u, b)
    return l//u


@lru_cache(maxsize=None)
def weight(b, p):
    """A rational proposal. Every returned bound is verified by powers."""
    lo, hi = 0, 10**7
    while hi-lo > 1:
        mid = (lo+hi)//2
        r = mid/10**7
        if (1-r**b)*r**p < 1-r:
            lo = mid
        else:
            hi = mid
    r = F(lo, 10**7)
    while (1-r**b)*r**p > 1-r:
        r -= F(1, 10**7)
    return r


def window(b, n, g, lower, C):
    delta = C-lower
    u = delta+n+1
    p = g-C
    r = weight(b, p)
    assert 0 < r < 1
    assert (1-r**b)*r**p <= 1-r
    return (u+delta+4 <= b and r**(-u)+r**(b-delta) < 1+r*r)


def run(ordered, unit, phase, details=None):
    f = {}
    for line in ordered.read_text(encoding="ascii").splitlines():
        b, y, l, loose, g, *_ = map(int, line.split())
        if 128 <= b <= 256:
            assert (b, y) not in f and loose <= g
            f[b, y] = (l, max(6, g))
    h = {}
    for line in unit.read_text(encoding="ascii").splitlines():
        b, y, l, low, high, C, first = map(int, line.split())
        assert (b, y) not in h and first <= low <= high <= C
        h[b, y] = l, low, high, C

    args = []
    tests = {}
    for b in range(128, 257):
        for cycle in cycles(b):
            y, l = cycle[0], len(cycle)
            key = b, y
            lf, g = f.pop(key)
            lh, low, high, C = h.pop(key)
            assert lf == lh == l
            G = orbits(b, l)
            L = max(x for x in cycle if 2*x < b-1)
            assert 5*(L+3-low) <= 3*b
            assert C <= (b+2)//3 and low+b-2 >= (b+1)//2+8
            assert g-C >= 6
            args.append(f"{b} {y} {l} {G} {g}\n")
            tests[key] = (l, G, g, low, high, C)
    assert not f and not h and len(tests) == 742
    completed = subprocess.run([str(phase.resolve())], input="".join(args),
                               text=True, stdout=subprocess.PIPE, check=True)
    left = []
    lengths = Counter()
    bases = set()
    for line in completed.stdout.splitlines():
        b, y, l, G, n, horizon, *floor = map(int, line.split())
        lf, G0, g, low, high, C = tests.pop((b, y))
        assert l == lf and G == G0 and 1 <= n <= G and 0 <= horizon < b*b
        assert len(floor) == G
        if details is not None:
            details[b, y] = (l, G, g, low, high, C, n, floor)
        lengths[n] += 1
        if not window(b, n, g, low, C):
            left.append((b, y, low, C, g, n))
            bases.add(b)
    assert not tests
    print("Required lengths", sorted(lengths.items()))
    print("Out of 742 cycles", 742-len(left), "covered")
    print("Out of 129 bases", 129-len(bases), "fully covered")
    for row in left:
        print("Remaining", *row)
    return left


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    run(*(Path(name) for name in sys.argv[1:]))
