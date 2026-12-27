"""Finite arithmetic in LateEscape, not a test of asymptotic onset."""
from collections import Counter
from math import gcd
from random import Random

from verify_split_rows import digits as s


def coordinates(b, rng, counts):
    D = b-1
    for _ in range(900):
        h = rng.randint(4, 15)
        P, Q = b**h, b**(h-1)
        delta = rng.randrange(0, b//6+1)
        a0 = rng.randrange(-b//6, b//6+1)
        C = a0+delta
        i = rng.randrange(delta+1, b)
        A = C-i
        L = (i-delta)*Q
        z = rng.randrange(0, P-L)
        t = rng.randrange(P)
        y = L+z
        y1 = y+s(y, b)+A-s(t, b)
        z1 = z+s(z, b)+a0-s(t, b)
        assert y1 == L+z1
        assert (y-t+A-1-z+t-a0+1) % D == 0
        assert (z1-(t+1)+a0-1-2*(z-t+a0-1)) % D == 0
        j = i-delta-1
        assert y-Q == j*Q+z
        assert y1-Q == y-Q+s(y-Q, b)+a0-s(j*P+t, b)
        assert y1-(L+Q) == z1-Q
        assert (z1-Q+a0-1-(z1-P+a0-1)) % D == 0
        counts["matched positions"] += 1
        v = rng.randint(0, delta)
        c = C-v
        dtype = rng.randrange(3)
        k = min(v, 2-dtype)
        if not k:
            continue
        m = rng.randrange(0, b-i+v-k)
        p = i-v+k+m
        T = m*Q
        time = rng.randrange((b-p)*Q)
        x = rng.randrange(-Q, (b-p)*Q)
        sig = s(x % Q, b)+x//Q
        assert s(p*Q+x, b) == p+sig
        assert s(T+time, b) == m+s(time, b)
        assert s(p*Q+x, b)+A-s(T+time, b) == sig+c+k-s(time, b)
        assert (p*Q+x-(T+time)+A-1-(x-time+c+k-1)) % D == 0
        counts["changed coefficients"] += 1


def real_steps(b, rng, counts):
    D = b-1
    for h in (2, 3):
        P = b**h
        Q = P//b
        for _ in range(25):
            delta = 1
            a0 = rng.randint(-2, 2)
            C = delta+a0
            val = rng.randrange(Q)
            t_global = 0
            start = val
            stopped = False
            for i in range(2, min(b, 7)):
                block_d = P-D*h-C+i
                pos = P-1-(i-delta)*Q-start
                z = start
                for t in range(P):
                    if not 0 <= z < P-(i-delta)*Q:
                        stopped = True
                        break
                    assert pos == (t+1)*P-1-(i-delta)*Q-z
                    assert val == z+(i-delta-1)*Q
                    pos += block_d+s(pos, b)
                    val += s(val, b)+a0-s(t_global, b)
                    z += s(z, b)+a0-s(t, b)
                    assert val == z+(i-delta-1)*Q
                    t_global += 1
                    counts["physical inputs"] += 1
                    if (t+1) % Q == 0:
                        counts["complete subcells"] += 1
                if stopped:
                    counts["small chart stops"] += 1
                    break
                start = z-Q
                counts["whole cells"] += 1


def rotations(data):
    for b in range(4, 670):
        D = b-1
        m = D//(D & -D)
        left = set(range(1, m))
        while left:
            y = min(left)
            orb = []
            while y in left:
                left.remove(y)
                orb.append(y)
                y = (2*y) % m
            ell = len(orb)
            Q = b**(ell.bit_length()+2)
            u = ell//gcd(ell, Q)
            assert u < b/2
            assert {(j*Q) % ell for j in range(b//2+1)} == {
                (j*b*Q) % ell for j in range(u)
            }
            data["rotation orbits"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(132)
    stats = Counter()
    for base in (4, 5, 7, 10, 13, 24, 31, 100, 609):
        coordinates(base, gen, stats)
        if base < 30:
            real_steps(base, gen, stats)
    rotations(stats)
    assert stats['complete subcells'] > 0
    print(dict(stats))
