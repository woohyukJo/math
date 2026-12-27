"""Finite arithmetic checks for DenseTables, including degenerate rotations."""
from collections import Counter
from math import gcd
from random import Random


def tags(rng, stats):
    for b in range(4, 115):
        D = b-1
        for _ in range(60):
            period = rng.randint(2, D)
            u = period
            while gcd(u, b) > 1:
                u //= gcd(u, b)
            g = period//u
            h = 16
            P, Q = b**h, b**(h-1)
            assert Q % g == 0 and gcd(Q, u) == 1
            slope = (D+pow(Q, -1, u)) % u
            step = g*slope % u
            j0, v = rng.randrange(g), rng.randint(1, 17)
            k1, k2 = rng.sample(range(12, 68), 2)
            j1, j2 = j0+g*k1, j0+g*k2
            a1 = rng.randrange(4, b+4)
            a2 = (a1+(k2-k1)*step) % u+u
            def tag(j, a):
                return ((j+v-1+a-1)*Q-j*(P+1)) % period
            assert tag(j1, a1) == tag(j2, a2)
            for z in (-2, -1, 0, 1, 2):
                same = tag(j1, a1) == tag(j2, a2+z)
                assert same == ((a1-k1*step-a2-z+k2*step) % u == 0)
                stats["tag equations"] += 1


def dist(v, u):
    return min(v % u, (-v) % u)


def gap(pts, u):
    pts = sorted(set(pts))
    return max(y-x for x, y in zip(pts, pts[1:]+[pts[0]+u]))


def rotations(rng, stats):
    for _ in range(2500):
        t = rng.randint(1, 14)
        M = rng.randint(16*t, 35*t)
        start = rng.randint(1, 10**5)
        u = rng.randint(1, 10**6)
        step = rng.randint(0, u-1)
        if rng.randrange(2):
            q0 = rng.randint(1, t)
            step = (rng.randint(0, q0)*u//q0+rng.choice((-1, 0, 1))) % u
        q = min(range(1, 4*t+1), key=lambda j: dist(j*step, u))
        diff = dist(q*step, u)
        assert 4*t*diff <= u
        stats["pigeonhole"] += 1
        if 2*t*gap([(k*step) % u for k in range(start, start+M)], u) < u:
            continue
        assert diff*((M-1)//q) < u
        assert M*diff <= 2*q*u
        stats["gap"] += 1
        for k in range(0, M//8, q):
            assert M*dist(k*step, u) <= 2*k*u
            stats["smaller indices"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen, counts = Random(141), Counter()
    tags(gen, counts)
    rotations(gen, counts)
    assert counts["gap"] > 500
    print(dict(counts))
