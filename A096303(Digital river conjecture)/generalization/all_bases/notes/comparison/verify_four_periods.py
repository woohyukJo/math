"""Finite endpoint and quadrature identities for FourPeriods."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from random import Random


def coverage(start, middle, end):
    # Unit-argument seam in two periods, including both one-sided limits.
    assert end-start <= 1
    a, b = -start, 1-middle
    c, d = -middle, 1-end
    assert a <= d and b == c+1
    assert min(a, b) <= max(c, d) and min(c, d) <= max(a, b)
    assert min(a, b, c, d) <= c and max(a, b, c, d) >= c+1


def strip(samples, tau):
    lo, hi = min(samples), max(samples)
    n1, n2 = ceil(lo)-1, floor(hi)
    positive = hi < n1+1+tau/4
    negative = lo > n2-tau/4
    for y in samples:
        assert floor(y-tau/2) <= ceil(y)-1
        assert floor(y+tau/2) >= floor(y)
        if positive:
            assert floor(y-tau/2) <= n1 <= ceil(y)-1
        else:
            assert lo <= n1+1 < n1+1+tau/4 <= hi
        if negative:
            assert floor(y) <= n2 <= floor(y+tau/2)
        else:
            assert lo <= n2-tau/4 < n2 <= hi
    if positive or negative:
        assert hi-lo < 1+tau/4
        for k in (0, 2):
            if samples[k+2]-samples[k] <= 1:
                coverage(*samples[k:k+3])
                break
        else:
            raise AssertionError("No covering pair")


def integral(rng, n, width):
    # Midpoint quadrature for a decreasing step function on a uniform grid.
    q = width//4
    ys = [rng.randrange(1, 1000) for _ in range(n+width)]
    ys.sort(reverse=True)
    gap = min(ys[i]-ys[i+n+2*q] for i in range(width-2*q))
    area = sum(ys[i]-ys[i+width] for i in range(n))
    assert area == sum(ys[:width])-sum(ys[-width:])
    assert area >= sum(ys[:q])-sum(ys[-q:]) >= q*gap


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(752)
    tau = Q(1, 10)
    grid = (Q(-1, 40), Q(0), Q(1, 80), Q(1, 40), Q(79, 80), Q(1))
    for sample in product(grid, repeat=5):
        strip(sample, tau)
    for _ in range(600):
        strip([Q(rng.randint(-160, 160), 80) for _ in range(5)], tau)
        integral(rng, 256, 4*rng.randrange(1, 8))
    print("strip tests", len(grid)**5+600, "integral identities", 600)
