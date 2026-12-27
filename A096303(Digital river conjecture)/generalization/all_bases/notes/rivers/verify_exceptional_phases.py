"""Integer checks for the phase counts and the two cells in ExceptionalPhases."""
from collections import Counter
from math import gcd
from random import Random


def orders(counts):
    for b in range(4, 2500):
        D = b-1
        m = D//(D & -D)
        if m == 1:
            continue
        ell, r = 1, 2 % m
        while r != 1:
            ell += 1
            r = 2*r % m
        u = ell
        while gcd(u, b) > 1:
            u //= gcd(u, b)
        g = ell//u
        assert 2*u < b
        counts["maximal orders"] += 1
        if 2*ell <= b:
            continue
        assert m == D
        p = next(i for i in range(2, m+1) if m % i == 0)
        a = 0
        while m % p == 0:
            m //= p
            a += 1
        assert m == 1 and ell == (p-1)*p**(a-1)
        assert ((p-1)//2-p//4) % 2 == 1
        assert p % 8 in (3, 5) and g in (2, 4) and 8*u > b
        counts["above half"] += 1


def margins(rng, counts):
    for _ in range(4500):
        b = rng.randrange(10**7, 10**14)
        delta = rng.randrange(1, b//10**5)
        K = 502*b//1000
        J = 504*b//1000
        m = 6*b//10000
        K2 = rng.randrange(506*b//100000, b//100+1)//20
        assert K+10+3*delta < J
        assert 500*b < 997*K
        assert 0 < K2+1 <= m-1
        assert 505*b//1000-m-2 >= J
        assert 505*b//1000-3*delta-7 > b//2
        assert 503*b < 1000*J
        assert m < 505*b//1000-3*delta-7
        for z in (0, 1, m):
            assert (505*b-1000*z-1001) >= 1000*J
            assert 100*(b-z) >= 99*b
        counts["two levels"] += 1

        g = rng.randrange(1, 80)
        rises = [min(j, g-j)*rng.randrange(1, 4) for j in range(g)]
        # The following construction enforces the directed adjacent bound.
        c = [rng.randrange(3)]
        for j in range(1, g):
            c.append(max(c[-1]-3, rises[j]))
        for j in range(g-1, 0, -1):
            c[j] = min(c[j], c[(j+1) % g]+3)
        assert all(c[j] <= c[(j+1) % g]+3 for j in range(g))
        A = min(max(c)+2, max(c)+rng.randrange(0, 10))
        assert 0 <= A-min(c) <= 3*g+2
        start = rng.randrange(g)
        assert {(start+j) % g for j in range(4, g+4)} == set(range(g))
        counts["orbit ranges"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    data = Counter()
    gen = Random(133)
    orders(data)
    margins(gen, data)
    print(dict(data))
