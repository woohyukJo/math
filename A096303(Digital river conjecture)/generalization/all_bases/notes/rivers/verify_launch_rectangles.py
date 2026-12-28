"""Finite identity checks for LaunchRectangles. No tests for infinite success."""
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

from verify_record_runs import factors
from verify_single_drift import digits


def coordinates(b, rng, stats):
    D = b-1
    r0 = Fraction(2, 3)
    L = (1-r0**b)/(1-r0)
    assert L*r0**3 < 1 and L > 2
    for repeat in range(16):
        N = rng.randint(1, b-4)
        delta = rng.randint(0, b-N-4)
        U = delta+N+1
        W = rng.randint(1, b-U-2)
        h = rng.randrange(6, 14)
        Q, R = b**(h-1), b**(h-2)
        P = b*Q
        r = Fraction(rng.randint(72, 99), 100)
        VW = (1-r**W)/(1-r**b)
        VU = (1-r**U)/(1-r**b)
        assert (VW+r**(-U)*VU < 1) == (r**(-U)+r**b < 1+r**W)
        if VW+r**(-U)*VU < 1:
            assert (1-r**b)/(1-r) > r**(-U)
            stats["strict weight tests"] += 1
        C = rng.randint(1-b, (b+2)//3)
        c = C-delta
        v = rng.randint(0, delta)
        a = C-v
        j = rng.randint(3, N+2)
        q = j+v
        d = b-q
        assert W+1 <= d <= b-3
        k = rng.randrange(W)
        t = rng.randrange((d-k)*Q)
        y = rng.randrange((d-k)*Q)
        assert s(b, (q+k)*Q+t) == q+k+s(b, t)
        assert C+j+s(b, k*Q+y)-s(b, (q+k)*Q+t) == a+s(b, y)-s(b, t)
        if k+v < d:
            y = rng.randrange((d-k-v)*Q)
            assert C+j+s(b, (k+v)*Q+y)-s(b, (q+k)*Q+t) == C+s(b, y)-s(b, t)
            if k+v > 0:
                z = rng.randrange(Q)
                assert s(b, (k+v)*Q-1-z) == k+v-1+D*(h-1)-s(b, z)
        M = delta+j+1
        assert M*R < Q
        u = rng.randrange(M*Q)
        assert C+j-1+s(b, P-M*Q+u) == c+D-1+s(b, u)
        J = rng.randrange(b)
        v0 = rng.randrange(R-R//b)
        w = rng.randrange(R)
        assert s(b, J*R+R//b+v0) == J+1+s(b, v0)
        assert s(b, (J+1)*R+w) == J+1-D*(J == b-1)+s(b, w)
        miss = rng.randrange(3*D)
        tag = (a-2-miss) % D
        n = rng.randrange(40, 120)
        x = D*n+a-2-miss-s(b, miss)
        assert x > 0 and (x+a-2-2*tag) % D == 0
        stats["prefix and miss tests"] += 1


def rectangles(b, ell, rng, stats):
    G, u = factors(b, ell)
    Q = 0 if u == 1 else G*pow(G, -1, u) % ell
    assert Q % G == 0 and (Q-1) % u == 0
    assert gcd(1+(b-1)*Q, ell) == 1
    N = rng.randint(1, b-4)
    W = rng.randint(1, b-N-3)
    values = [rng.randrange(b-N-W-2) for _ in range(G)]
    first = rng.randrange(ell)
    seen = set()
    rows = set()
    for a in range(N):
        j = N+2-a
        current = (first+a*(b*Q+1)) % ell
        Z = (first+(N+2)*Q+a*(1+(b-1)*Q)) % ell
        base = (Z+values[Z % G]*Q) % ell
        rows.add(base)
        row = {(base+k*Q) % ell for k in range(W)}
        direct = {(current+(j+values[current % G]+k)*Q) % ell for k in range(W)}
        assert row == direct
        assert len(row) == min(W, u)
        seen.update(row)
    assert len(rows) == min(N, ell)
    assert len(seen) >= max(min(N, ell), min(N, G)*min(W, u))
    stats["rectangles"] += 1


s = digits
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    random = Random(293)
    counts = Counter()
    for base in range(11, 152):
        coordinates(base, random, counts)
        for length in range(1, base-1):
            rectangles(base, length, random, counts)
    print(dict(counts))
