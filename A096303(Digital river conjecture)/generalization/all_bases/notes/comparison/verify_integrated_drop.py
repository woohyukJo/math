"""Exact step-potential tests for IntegratedDrop."""
from fractions import Fraction as Q
from math import floor, ceil
from random import Random


def potential(a, x, y, w, c, sign):
    # K_+ uses y-u, K_- uses y+u.
    u0 = y-floor(y) if sign == 1 else ceil(y)-y
    intervals = [(0, w)] if not (0 < u0 < w) else [(0, u0), (u0, w)]
    total = 0
    for l, r in intervals:
        q = floor(y-sign*(l+r)/2)
        u = (a+x-y+q-c)*sign
        total += r-min(r, max(l, u)) if sign == 1 else min(r, max(l, u))-l
    return total


def check():
    rng = Random(903)
    w = Q(1, 8)
    for _ in range(3000):
        y = Q(rng.randint(-500, 500), 128)
        x = Q(rng.randrange(800), 1000)
        a = Q(rng.randint(-30, 30), 8)
        c = Q(rng.randint(-100, 100), 16)
        dx, dy = Q(1, 10000), Q(rng.randint(-12, 12), 10000)
        for sign in (1, -1):
            k = potential(a, x, y, w, c, sign)
            new = potential(a, x+dx, y+dy, w, c, sign)
            assert 0 <= k <= w and abs(k-new) <= max(abs(dy), abs(dx-dy))
            z = a+x-y
            if 0 < k < w:
                if sign == 1:
                    assert z-w+floor(y-w) < c < z+ceil(y)-1
                else:
                    assert z+floor(y) < c < z+w+floor(y+w)
            # Test a decreasing integer staircase for the seam.
            c0 = z+floor(y)-3
            mass = sum(potential(a, 0, y, w, c0+j, sign)
                       -potential(a, 1, y, w, c0+j, sign)
                       for j in range(8))
            assert mass == w
    for n in range(1001):
        t = Q(n, 1000)
        assert max(0, t-Q(1, 8))+max(0, 1-t-Q(1, 8)) >= Q(3, 4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
    print("6000 endpoint, Lipschitz and seam cases; 1001 split lengths")
