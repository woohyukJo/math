"""Exact arithmetic for TwoSlopes. No asymptotic digit estimates here."""
from collections import Counter
from math import gcd
from random import Random


def tags(gen, stats):
    for _ in range(15000):
        b = gen.randrange(9, 280)
        ell = gen.randrange(1, b)
        D = b-1
        Q = b**gen.randint(10, 13)
        g = gcd(ell, Q)
        u = ell//g
        assert gcd(u, Q) == 1
        inv = pow(Q, -1, u)
        hop = b*Q+1
        v = gen.randrange(1, b)
        i = gen.randrange(6, b+6)
        j = i+g*gen.randrange(1, 60)
        x = gen.randrange(ell)
        p = (x-(j-i)*hop) % ell
        a = gen.randrange(3, b+3)
        c = a+((D+inv)*(j-i)) % u
        assert ((p+(j+v+c-2)*Q)-(x+(i+v+a-2)*Q)) % ell == 0
        for k in (1, 2):
            # The displacement after subtracting the common slope.
            assert (c-a+(k+1)*(j-i)-(D+inv+k+1)*(j-i)) % u == 0
        assert (((p-1+(j+v-2)*Q)-(x-1+(i+v-2)*Q)) % ell == 0) == (
                (D+inv)*(j-i) % u == 0)
        stats["phase pairs"] += 1


def signed(a, u):
    return (a+u//2) % u-u//2


def rotation(gen, stats):
    for _ in range(3200):
        m = gen.randint(1, 7)
        g = gen.randint(1, 4)
        N = gen.randrange(3*m*m+4, 200)
        u = gen.randrange(1000*m*m, 15000*m*m)
        R = gen.randrange(1, u//(5*m))
        # Construct clusters from actual residues. Choose several
        # near-rational steps as well as unrelated ones.
        v = gen.choice([gen.randrange(u), (u//m)*gen.randrange(m)+gen.randint(-5, 5)])
        labels = []
        for a in (v, v+g):
            centers = []
            chosen = []
            for z in range(N):
                val = z*a % u
                key = next((h for h, c in enumerate(centers)
                            if abs(signed(val-c, u)) <= R//2), len(centers))
                if key == len(centers):
                    centers.append(val)
                chosen.append(key)
                if len(centers) > m:
                    break
            labels.append(chosen)
            if len(centers) > m:
                break
        if len(centers) > m:
            stats["more than m data"] += 1
            continue
        prev = {}
        for z, label in enumerate(zip(*labels)):
            if label in prev:
                q = z-prev[label]
                break
            prev[label] = z
        assert 1 <= q <= m*m
        steps = [signed(q*a, u) for a in (v, v+g)]
        n = (N-1)//q
        for a in steps:
            assert abs(a) <= R and n*abs(a) <= 4*m*R
        assert n*q*g <= 8*m*R
        stats["simultaneous small steps"] += 1


def intervals(stats):
    for K in range(1000, 9000, 17):
        for k, lo, hi in ((1, 73, 77), (2, 43, 47)):
            left = (lo*K+99)//100
            right = hi*K//100
            assert left-4 > 40*K//100 and right < 88*K//100
            assert (k+1)*(left-1) > K and k*right < K
            for g in range(1, K//200):
                assert (right-left+1)//g >= K//(40*g)
                stats["interval lengths"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(175)
    total = Counter()
    tags(rng, total)
    rotation(rng, total)
    intervals(total)
    print(dict(total))
