"""Finite checks for SurvivorRecursion and DeepBands.

The small crossing examples use a shorter marker and an arbitrary
coefficient. They check the common-clock factorization only.
"""
from collections import Counter
from random import Random

from verify_weighted_boost import digits as s


def clips(b, rng, counts):
    D = b-1
    for _ in range(400):
        h = rng.randrange(6, 30)
        n = rng.randrange(h+2, 4*h)
        Q, S = b**h, b**n
        a = rng.randrange(-b, b+1)
        t = S-rng.randrange(1, b**h)
        B = D*(n-h)-a
        for y in (rng.randrange(0, Q), -1, -rng.randrange(1, Q)):
            x = Q-1-y
            new = Q-1-(x+s(x, b)+a-s(t, b))
            u = S-1-t
            if y >= 0:
                assert new == y+s(y, b)+B-s(u, b)
            else:
                assert new == y+D*h-1-s(-1-y, b)+B-s(u, b)
                if y+D*h-1 >= s(-1-y, b):
                    assert max(new, 0) >= B-s(u, b)
            counts["clip"] += 1
        l = rng.randrange(1, n)
        d = max(D*(n-l)+D*(D*n+1).bit_length()+2, 1)
        R = max(0, D*n-d)
        if R:
            r = rng.randint(1, R)
            assert s(b**l-r, b) >= R
            counts["holding the pivot"] += 1


def records(b, counts):
    Q, S, d = b**3, b**3, b-1
    V = min(12, S//4)
    for a in range(1, 2*b, 2):
        images = {}
        for start in range(S-Q//3, S+2):
            t0 = start
            for x0 in range(Q//2, Q, max(1, Q//23)):
                x = x0
                states = {}
                t = t0
                while t <= 2*S and 0 <= x < 2*Q:
                    states[t] = x
                    x += s(x, b)+a-s(t, b)
                    t += 1
                if S+V not in states or states[S+V] < Q:
                    continue
                t = S+V
                while t > S and states.get(t-1, -1) >= Q:
                    t -= 1
                x = states[t]-Q
                phase = (x-(t-S)+a-1) % d
                for i in range(t-S, V):
                    assert 0 <= x < Q
                    x += s(x, b)+a-s(i, b)
                    phase = 2*phase % d
                    assert x == states[S+i+1]-Q
                    assert phase == (x-i+a-2) % d
                    counts["shifted comparison"] += 1
                key = (S, x)
                suffix = [states[j]-Q for j in range(S+V, max(states)+1)]
                if key in images:
                    assert suffix == images[key]
                    counts["shared suffix"] += 1
                images[key] = suffix
                counts["records"] += 1


def nested(b, rng, counts):
    for _ in range(500):
        h = rng.randrange(5, 14)
        Q = b**(h-1)
        T = b**(h+rng.randrange(2, 7))
        k = rng.randrange(1, b-1)
        U = b**rng.randrange(h-1, h+1)
        t = rng.randrange((b-1)*U)
        z = rng.randrange(Q)
        assert s((k+1)*Q+z, b)-s(k*T+U+t, b) == s(z, b)-s(t, b)
        counts["two pivots"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen, totals = Random(116), Counter()
    for base in (4, 5, 6, 9, 12, 15, 32):
        clips(base, gen, totals)
        nested(base, gen, totals)
        if base < 10:
            records(base, totals)
    assert totals["shared suffix"]
    print(dict(totals))
