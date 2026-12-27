"""Finite checks of digit translations and chain charges for SimultaneousCoverage."""
from collections import Counter
from fractions import Fraction as Fr
from random import Random

from verify_split_rows import digits


def held_clock(b, rng, c):
    D = b-1
    h = rng.randrange(5, 15)
    P = b**h
    Q, R = P//b, P//b**2
    H = D*h
    for _ in range(150):
        q = rng.randrange(5, b)
        t = (q-2)*Q
        coeff = rng.randint(-b//5, b//5)
        a = coeff+q
        drift = P-H-a
        gap = rng.randrange(1, 8*H+1)
        y = P-gap
        z = y-P
        pos = (t+1)*P-1-y
        assert pos == t*P-1-z
        used = 0
        while z < 0 and used < 3:
            i = t+used
            assert pos == i*P-1-z
            assert (z-(i-1)+a-1+pos+drift) % D == 0
            pos += digits(pos, b)+drift
            z += H+coeff+2-digits(used, b)-digits(-1-z, b)
            assert pos == (i+1)*P-1-z
            used += 1
            c["reindex"] += 1
        if h >= 12 and gap <= 4*H:
            assert z >= -2*H
            c["recovery"] += 1
        for l in (1, 2):
            shift = (q-l)*Q+(l+1)*R
            t0 = rng.randrange(Q-(l+1)*R)
            val = rng.randrange(P)
            out = val+digits(val, b)+a-digits(t0+shift, b)
            assert out == val+digits(val, b)+coeff-1-digits(t0, b)
            assert (a-shift-(coeff-1)) % D == 0
            c["lower coefficient"] += 1


def charges(rng, c):
    for _ in range(10000):
        b = rng.randrange(100000, 10**12)
        J0 = rng.randrange(100, b//100)
        J = rng.randrange(40*J0, b//2)
        K = J//20
        gap = rng.randrange(J0//20+1)
        a = rng.randrange(2, b//2)
        if a <= J0//2:
            assert a+4+3*gap < J0
            # In layer two a first low cut this early leaves half the height.
            assert J0-(a-1) >= Fr(J0, 2)
            assert J0//4+4+3*gap < Fr(J0, 2)
        else:
            assert min(a-3, K) >= J0//3
        g = rng.randrange(1, b)
        N = rng.randrange(20, b)
        assert min(g, N-N//4-3)*2 >= min(g, N)
        c["chain bounds"] += 1
    for g in range(1, 41):
        for N in range(12, 140):
            for offset in (0, g//2, g-1):
                orbits = {(offset+j) % g for j in range(N//4+4, N+1)}
                assert len(orbits) == min(g, N-N//4-3)
                assert 2*len(orbits) >= min(g, N)
                c["orbit counts"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(82)
    stats = Counter()
    for radix in [*range(12, 100), 10**6, 2**50+1]:
        held_clock(radix, rng, stats)
    charges(rng, stats)
    print(dict(stats))
