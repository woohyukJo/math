"""Checks of the translated cells and rank comparisons of GridTransport."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random

from verify_grid_descent import ext, s, steps


def charts(rng, stats):
    for b in [8, 13, 27, 58, 103]:
        D = b-1
        for _ in range(800):
            n = rng.randrange(2, 17)
            B = b**n
            C, L = rng.randrange(-b, b), rng.randrange(b)
            t = rng.randrange(B)
            x = rng.randrange(-B, 3*B)
            assert ext(3*B+x, b*B, b)+C+L-s(2*B+t, b) == (
                ext(x, B, b)+C+L+1-s(t, b))
            assert ((3*B+x)-(2*B+t)+C+L-1-(x-t+C+L)) % D == 0
            assert (b*B-1)//D == B+(B-1)//D
            stats["charts"] += 1
    for b, n in [(9, 2), (13, 2), (18, 2), (25, 2), (11, 3)]:
        B = b**n
        sums = [s(i, b) for i in range(3*B)]
        for C, L, start in product([-1, 0], [2, 3], [-B//b, -2, -1, 0]):
            # Finite trajectories in the large chart. Retain a comparison
            # only over times where the exact digit decomposition is valid.
            y = start
            for t in range(B):
                y += ext(y, b*B, b)+C+L-sums[t]
            first = y-B
            ok = True
            for t in range(B, 2*B):
                if not 0 <= y < b*B:
                    ok = False
                    break
                y += ext(y, b*B, b)+C+L-sums[t]
            if not ok:
                stats["first chart left"] += 1
                continue
            v = steps(first, n, C+L, b, B)-2*B
            assert y == 3*B+v
            stats["second cells"] += 1
            for t in range(2*B, 3*B):
                if not 0 <= y < b*B:
                    ok = False
                    break
                y += ext(y, b*B, b)+C+L-sums[t]
            if not ok:
                stats["second chart left"] += 1
                continue
            actual = steps(v, n, C+L+1, b, B)-2*B
            assert y == 5*B+actual
            assert (actual+C+L+1-pow(2, B, b-1)*(v+C+L)) % (b-1) == 0
            stats["third cells"] += 1


def rotation(stats):
    for b in range(2, 61):
        D = b-1
        for ell in range(2, 75):
            u = ell
            while gcd(u, b) > 1:
                u //= gcd(u, b)
            g = ell//u
            v = 0 if u == 1 else g*pow(g, -1, u) % ell
            orbit = set()
            a = pow(b, ell, ell)
            while a not in orbit:
                orbit.add(a)
                a = a*b % ell
            assert v in orbit and b*v % ell in orbit
            k = u//gcd(u, D)-1
            shifts = {(v*k+v*D*j) % ell for j in range(k+1)}
            assert len(shifts) == k+1
            assert all((x-v*k) % gcd(ell, v*D) == 0 for x in shifts)
            stats["phase cosets"] += 1


def ranks(stats):
    for r in range(1, 5):
        for following in product(range(r), repeat=r):
            for tail in product(range(r), repeat=r):
                for mask in range(1, 1 << r):
                    used = [i for i in range(r) if mask >> i & 1]
                    final = {tail[following[i]] for i in used}
                    if len(final) == r:
                        assert len(used) == len(set(following)) == r
                        stats["full parent ranks"] += 1
        for a in [1, 15, 80, 2**110]:
            E = a
            for _ in range(60):
                E = 3*r+E//4
            assert E <= 4*r
            assert 36*(E+r)**2 <= 900*r*r
            stats["counts"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    checks = Counter()
    charts(Random(153), checks)
    rotation(checks)
    ranks(checks)
    assert checks["third cells"] and checks["full parent ranks"] == 617
    print(dict(checks))
