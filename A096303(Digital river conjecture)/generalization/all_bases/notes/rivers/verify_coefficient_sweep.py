"""Arithmetic checks for the upper rank obtained by summing across coefficients."""
from collections import Counter
from math import gcd
from random import Random

from verify_label_counts import labels, order
from verify_repeated_cells import ext


def step_tests(b, rng, stats):
    D = b-1
    r = 1
    width = b*b
    n = max(5, b//2)
    B, V = b**n, b**(n-1)
    assert D*n < width < V
    for g in range(r, width+1, D):
        assert g+ext(g, B, b) <= width+r
        stats["positive gaps"] += 1
    for _ in range(2300):
        y = rng.randrange(-2*B, 4*B)
        z = y+V
        g = r+D*rng.randrange(-b*b, (width-r)//D+1)
        U = z+g
        assert U-z <= width
        assert ext(z, B, b) <= ext(y, B, b)+1
        assert U+ext(U, B, b)-(y+ext(y, B, b)+r+1+V) <= width
        stats["signed steps"] += 1
    for _ in range(150):
        # Start the test at the common cut, after prefix removal.
        U = rng.randrange(V//2, V)
        A = rng.randrange(-b, 2*b)
        y = rng.randrange(V//2, V)
        y -= (y+r+1-U) % D
        assert (U-y-r-1) % D == 0
        for i in range(85):
            cost = ext(V+i, B, b)
            U += ext(U, B, b)+A-cost
            y += ext(y, B, b)+A+r+1-cost
            assert (U-y-V-r) % D == 0 and U-y-V <= width
            stats["comparison iterations"] += 1


def sum_tests(rng, stats):
    for _ in range(2500):
        length = rng.randrange(20, 120)
        a, V, K = rng.randrange(1, 16), rng.randrange(10, 1200), rng.randrange(10, 160)
        minimum = [rng.randrange(-K*V, 1) for _ in range(a)]
        maximum = []
        for j in range(length):
            top = rng.randrange(minimum[j], 1)
            maximum.append(top)
            minimum.append(rng.randrange(max(-K*V, top-2*V), 1))
        widths = sum(hi-lo for hi, lo in zip(maximum, minimum))
        diff = sum(minimum[a:])-sum(minimum[:-a])
        assert diff == sum(minimum[-a:])-sum(minimum[:a])
        assert widths <= 2*V*length+diff <= 2*V*length+a*K*V
        stats["width sums"] += 1


def periods(stats):
    for b in range(3, 1600):
        m = b-1
        while m % 2 == 0:
            m //= 2
        ell_max = order(m)
        data = labels(m)
        assert max(data) == ell_max
        assert sum(ell**2*k for ell, k in data.items()) <= m*m
        for ell in data:
            u = ell
            while gcd(b, u) > 1:
                u //= gcd(b, u)
            g = ell//u
            Q = 0 if u == 1 else g*pow(g, -1, u) % ell
            assert gcd(1+(b-1)*Q, ell) == 1
            assert ell_max % ell == 0
            stats["periods"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(162)
    counts = Counter()
    for radix in [9, 15, 22, 37, 59, 76]:
        step_tests(radix, rng, counts)
    sum_tests(rng, counts)
    periods(counts)
    print(dict(counts))
