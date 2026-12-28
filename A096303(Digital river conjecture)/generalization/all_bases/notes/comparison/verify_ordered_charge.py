"""Summarize integer certificates for the ordered phase potential."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys

from verify_phase_charge import exp_upper


def cycles(b):
    D = b-1
    done = set()
    for y in range(D & -D, D, D & -D):
        if y in done:
            continue
        x = y
        orbit = []
        while x not in done:
            orbit.append(x)
            done.add(x)
            x = 2*x % D
        assert x == y
        yield orbit


@lru_cache(maxsize=None)
def clock_sum(b, length):
    return (exp_upper(F(length, b))-1)/(1/exp_upper(-F(1, b))-1)


@lru_cache(maxsize=None)
def expense(b):
    # PhaseCharge, with outward Taylor bounds from verify_phase_charge.
    r_lower = 1/exp_upper(F(1, b))
    den_lower = 1-exp_upper(F(-1))
    L = den_lower/(1-r_lower)
    E = 2*(1-r_lower)
    E += (1-1/L)**(-2)-1-2/L
    return E


@lru_cache(maxsize=None)
def trial_exponential(b, n):
    return exp_upper(F(n-1, b))


def previous(b, c):
    D = b-1
    R = (D-1).bit_length()
    m = max(F(D-1, D)/clock_sum(b, R),
            F(sum(min(x, D-x) for x in c), D)/clock_sum(b, len(c)))
    ratio = (1-expense(b))/(1-F(45, 100)*m)
    g = 2
    while g < b and trial_exponential(b, g) < ratio:
        g += 1
    return g


def report(path):
    raw = [tuple(map(int, line.split()))
           for line in path.read_text(encoding="ascii").splitlines()]
    by_case = {(b, y): (l, loose, ordered, p, m, p1, m1)
               for b, y, l, loose, ordered, p, m, p1, m1 in raw}
    assert len(raw) == len(by_case) == 1142
    groups = defaultdict(list)
    examples = {(60, 1), (64, 31), (100, 5), (128, 63), (132, 1)}
    for b in range(11, 257):
        for c in cycles(b):
            key = b, c[0]
            l, loose, ordered, p, m, p1, m1 = by_case.pop(key)
            assert l == len(c)
            assert 1 <= loose <= ordered <= b//2
            for v, q, a in [(loose, p, m), (ordered, p1, m1)]:
                if v > 1:
                    assert 1 <= a <= 9 and v <= q <= b//2
                    A = a+(3 if a <= 5 else 4)
                    assert F(b-1, b)**(q-v+1) < 1-F(A, b)-F(4*(A+1), b*b)
            old = previous(b, c)
            if key in examples:
                print("sample", b, c[0], l, old, loose, ordered)
            category = next(i for i in (31, 63, 127, 256) if b <= i)
            groups[category].append((b, old, max(old, loose),
                                     max(old, ordered), c[0]))
    assert not by_case
    for rg, values in groups.items():
        def average(index):
            return sum(F(row[index], row[0]) for row in values)/len(values)
        print("Through", rg, "count", len(values),
              "mean over cycles", [round(float(average(q)), 5) for q in (1, 2, 3)],
              "improved", sum(s > v for _, _, v, s, _ in values),
              "at .22b", [sum(100*row[q] >= 22*row[0] for row in values)
                          for q in (1, 2, 3)])
        if rg >= 127:
            print("below .22b", [(b, y, s) for b, _, _, s, y in values
                                   if 100*s < 22*b])


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python verify_ordered_charge.py path/to/certificate_output.txt")
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report(Path(sys.argv[1]))
