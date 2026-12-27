"""Arithmetic models for FiniteUnitBracket and FiniteTracking.

Compare the finite ordered test with exhaustive small reachable sets. The
digit estimates that require a sufficiently large radix are tested separately.
No asymptotic witness table is constructed in these examples.
"""
from collections import Counter
from random import Random

from verify_weighted_boost import digits as s, signed


def phase_max(b, n, a, p, H, gamma, exhaustive):
    D = b-1
    P = b**n
    values = set()
    d = p
    for t in range(P+1):
        low = (d+t+1-a) % D
        values.update(range(low, H+1, D))
        x = max(values)
        if x >= P-gamma:
            return t
        if t == P:
            break
        d = 2*d % D
        new_low = (d+t+2-a) % D
        costs = s(t, b)
        if exhaustive:
            reach = set()
            for y in values:
                top = y+s(y, b)+a-costs
                assert (top-new_low) % D == 0
                reach.update(range(new_low, top+1, D))
            values = reach
            if values:
                assert values == set(range(new_low, max(values)+1, D))
        else:
            top = max(y+s(y, b) for y in range(x, max(-1, x-D*n-1), -D))+a-costs
            values = {top} if top >= 0 else set()
    return None


def ordered_tests(rng, stats):
    for b in range(4, 15):
        D = b-1
        stable = D & -D
        for _ in range(45):
            p = rng.randrange(D//stable)*stable
            a = rng.randrange(-b, b+1)
            H = rng.randrange(D, 2*b+1)
            g = rng.randrange(b)
            t = phase_max(b, 2, a, p, H, g, True)
            assert t == phase_max(b, 2, a, p, H, g, False)
            stats["ordered tests"] += 1
            if t is not None:
                pp = next(i for i in range(0, D, stable) if 2*i % D == p)
                t1 = phase_max(b, 2, a+1, pp, H, g+3*b, False)
                assert t1 is not None and t1 <= t+1
                stats["adjacent orbit"] += 1


def weights(b, rng, stats):
    D = b-1
    # Use a small demonstration mesh with 4 < j < l < b.
    l = min(b-1, 16)
    j = l-4
    S, Z = b**l, b**j
    W = b*b+Z
    for _ in range(180):
        g = rng.randrange(W+1)
        g -= (g-2) % D
        if g >= 0:
            assert g+s(g, b) <= W+2
        for g in (2, b*b-b+3, Z-D+1, Z+1, W-D, W):
            if (g-2) % D == 0 and 0 <= g <= W:
                assert g+s(g, b) <= W+2
        stats["tracking margin"] += 1
        q = rng.randrange(l, 2*l+1)
        u = rng.randrange(12*Z)
        z = u-12*Z
        assert signed(z, q, b) == s(u, b)+D*(q-j)-12
        stats["recovery"] += 1
        f = rng.randrange(1, b)
        B = f*b**q
        r, w = rng.randrange(b**q), rng.randrange(b**q)
        a = rng.randrange(-b, b+1)
        x = B-1-r
        out = x+s(x, b)+a-s(B-1-w, b)
        assert B-1-out == r+s(r, b)-a-s(w, b)
        i = rng.randrange(S)
        out = x+s(x, b)+a-s(B+i, b)
        assert B-1-out == r+s(r, b)+1-D*q-a+s(i, b)
        stats["wait"] += 1
        t = rng.randrange(1, b-1)
        i = rng.randrange(t*S)
        x = rng.randrange(t*S)
        pivot = (b-t)*S
        assert s(pivot+x, b)-s(pivot+i, b) == s(x, b)-s(i, b)
        V = min(6, b-1)
        i = rng.randrange(V*S//b, S)
        assert s(i, b)-s(i-V*S//b, b) == V
        stats["extraction"] += 1
        q0 = rng.randrange(t)
        q1 = rng.randrange(q0+1)
        y, w = rng.randrange(S), rng.randrange(S)
        x, i = q1*S+y, q0*S+w
        assert s(B+x, b)-s(B+i, b) >= s(x, b)-s(i, b)
        stats["matched chart"] += 1


def brackets(stats):
    for b in (53, 156, 401, 1000, 2**15+1):
        D = b-1
        for gap in range(1, 24):
            m = 200+20*gap
            for n in (m, m+b, m+4*b):
                I = D*(n+1)+2*b
                a = n-9
                assert b**min(20, a-m+20) >= I
                assert b**min(100, a-12) > b*I*I
                assert b**min(100, n-12) >= b**4*(n+1)**12
                stats["delay arithmetic"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(91)
    data = Counter()
    ordered_tests(gen, data)
    for radix in (17, 19, 32, 53, 97, 156, 501, 2**25, 10**15+1):
        weights(radix, gen, data)
    brackets(data)
    print(dict(data))
