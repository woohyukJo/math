"""Finite arithmetic for HarmonicBound, HarmonicPassage and HarmonicRuns.

Check the piecewise formulas, the grid and the integer schedules. All
calculations use exact rational or integer arithmetic.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor
from random import Random

from verify_weighted_boost import digits


H = [F(0)]
for index in range(1, 181):
    H.append(H[-1]+F(1, index))


def phi(x):
    if x < 1:
        return F(1)
    k = bisect_right(H, x)-1
    assert k+1 < len(H)
    return (1+H[k]-x)/k


def inverse(z):
    k = floor(1/z)
    return 1+H[k]-k*z


def harmonic(rng, stats):
    for k in range(1, 110):
        assert phi(H[k]) == F(1, k)
        for v in range(11):
            x = H[k]+F(v, 11*(k+1))
            y = phi(x)
            assert inverse(y) == x
            j = floor(1/y)
            assert x-y == 1+H[j]-(j+1)*y
            stats["inverse pieces"] += 1
            if k >= 2:
                assert H[k-1] <= x-y < H[k]
    for i in range(1, 139):
        z = F(i, 120)
        assert (phi(2*z) > z) == (z < F(2, 3))
        assert (phi(2*z) < z) == (z > F(2, 3))
        stats["symmetric allowance"] += 1
    for _ in range(150):
        C = F(rng.randint(1000, 2400), rng.randint(1, 10))
        k = rng.randint(1, 35)
        D = C*(H[k]+F(rng.randint(0, 99), 100*(k+1)))
        start = D
        value = D-rng.randrange(0, floor(D)+1)
        count = 0
        while value >= C:
            value -= C*phi(value/C)
            D += 1
            count += 1
            assert value >= 0
        assert count <= k
        assert C*(phi(start/C)-phi(D/C)) <= 1
        stats["constant leading digit"] += 1


def schedule(rng, stats):
    # Scaled-up padding compared with the slope error makes the finite
    # steps follow the hypotheses of (6), even right at a breakpoint.
    K, padding, rho = 500000, 180, F(1, 20)
    Z, X = [F(0), F(K)], [F(0), F(K)]
    for k in range(1, 111):
        Z.append(k*Z[-1]/(k+1+rho))
        X.append(X[-1]+Z[-1])
    def f(z):
        k = bisect_right(X, z)-1
        assert 1 <= k < len(Z)-1
        return Z[k]-padding-(1+rho)*(z-X[k])/k
    for k in range(1, 85):
        a, end = ceil(X[k]), ceil(X[k+1])
        for d in (a, a+1, end-1, end-2, end-k, rng.randrange(a, end)):
            for start in (0, 1):
                if d-start < K:
                    continue
                v = start
                n = 0
                while d+n-v >= K:
                    z = d+n-v
                    v += ceil(f(z))
                    n += 1
                    assert d+n-v >= 0 and n <= 2*k+10
                assert 0 <= d+n-v < K
                assert n >= k
                assert f(d)-f(d+n) >= 1
                stats["integer schedule"] += 1


def translated(b, rng, stats):
    for _ in range(320):
        h = rng.randint(5, 10)
        P = b**h
        Q, R = P//b, P//(b*b)
        u, v = rng.randrange(b-1), rng.randrange(1, b-1)
        a = rng.randint(-b, b)
        i = rng.randrange(b-2)
        x = rng.randrange(Q)
        t = rng.randrange((b-v)*R)
        assert digits(i*Q+x, b)+a-digits(u*Q+v*R+t, b) == (
            digits(x, b)+a+i-u-v-digits(t, b))
        assert (i*Q-u*Q-v*R-i+u+v) % (b-1) == 0
        j = rng.randrange(b)
        D0, d = j+i-u, j+i-u-v
        jump = rng.randrange(b-v)
        assert D0-(j+i+1-u) == -1
        assert (j+i+1-u-(v+jump)) == d+1-jump
        assert j+i+1-(u+1) == D0
        stats["two digits"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(92)
    counts = Counter()
    harmonic(gen, counts)
    schedule(gen, counts)
    for base in (5, 6, 9, 14, 21, 38, 99, 10**15+1):
        translated(base, gen, counts)
    print(dict(counts))
