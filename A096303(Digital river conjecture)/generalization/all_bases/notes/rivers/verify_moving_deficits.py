"""Projection and finite incidence checks for MovingDeficits."""
from collections import Counter
from itertools import product
from math import ceil, log
from random import Random

from verify_exit_stream import digit_sum


def projection(b, rng, counts):
    D = b-1
    for _ in range(300):
        h = rng.randint(4, 26)
        P = b**h
        a = rng.randint(-D, D)
        offset = D*P
        start = rng.randint(0, P-1)
        x = rng.randint(0, P-1)
        for t in range(start, min(P, start+10)):
            y = offset+x
            clock = offset+t
            assert (y-clock+a-1-x+t-a+1) % D == 0
            small = x+digit_sum(x, b)+a-digit_sum(t, b)
            large = y+digit_sum(y, b)+a-digit_sum(clock, b)
            assert large == offset+small
            assert b*P-1-large == P-1-small
            counts["projected steps"] += 1
            if not 0 <= small < P:
                break
            x = small


def bands(b, rng, counts):
    D = b-1
    for t in range(4, 16):
        N = 2**t
        V = 3*D*N
        L = 1
        while b**L < 4*V+4:
            L += 1
        h0 = rng.randrange(1, 7)
        size = rng.randint(1, 3*(L+h0))
        # Arbitrary records from one common short list.
        values = [rng.randrange(V+1) for _ in range(size)]
        R = ceil(7*log(2+2*N))
        bad = set()
        for v in values:
            lower = max(N, -((R-v)//D))
            upper = min(2*N, (R+v)//D)
            for h in range(lower, upper+1):
                assert abs(v-D*h) <= R
                bad.add(h)
        assert len(bad) <= size*(1+2*R//D)
        assert V < b**(L+h0)/2
        counts["bands"] += 1


def orbit_steps(g, counts):
    for data in product(range(3), repeat=g):
        bottom, top = min(data), max(data)
        if bottom == top:
            continue
        candidates = [r for r in range(g)
                      if data[r] == top and data[r-1] < top]
        assert candidates
        for r in candidates:
            assert top+1 >= data[r-1]+2
        for level in range(top+1, top+6):
            assert any(level >= v+2 for v in data)
        if top-1 in data:
            assert top-1 >= bottom
            counts["intervening coefficient"] += 1
        else:
            assert top == bottom+2 and len(set(data)) == 2
            counts["skipped middle"] += 1
        counts["cyclic predecessor"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    gen = Random(135)
    for base in (4, 6, 10, 17, 45, 93, 211, 598):
        projection(base, gen, stats)
        bands(base, gen, stats)
    for g in range(1, 10):
        orbit_steps(g, stats)
    print(dict(stats))
