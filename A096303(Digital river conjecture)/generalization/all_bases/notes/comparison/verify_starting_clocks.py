"""Finite identities for StartingClocks and TwoAboveExits.

No input coefficient in this script is used to approximate a threshold.
"""
from collections import Counter
from itertools import product
from random import Random

from verify_weighted_boost import digits as s


def gaps(b, gen, counts):
    D = b-1
    for p in range(5):
        marked = [t for t in range(b**4+1) if s(t, b) <= p+2]
        for j, k in zip(marked, marked[1:]):
            if k == j+1:
                continue
            assert s(j, b) == p+2
            for t in (j+1, k-1, gen.randrange(j+1, k)):
                assert s(t, b) == p+2+s(t-j, b)
                Y = b**5
                z = gen.randrange(Y)
                a = gen.randint(-b, b)
                assert s(Y+z, b)+a+p-s(t, b) == s(z, b)+a-1-s(t-j, b)
                assert (Y+z-t+a+p-(z-(t-j)+a-1)) % D == 0
                counts["shifted gap"] += 1


def entering(b, gen, counts):
    D = b-1
    for _ in range(500):
        h = gen.randrange(4, 24)
        i = gen.randrange(2, 16)
        T = b**(h+i)
        P = b**h
        d = gen.randint(2, D)
        t = gen.randint(1, d*T)
        S = 1
        while b*S < t:
            S *= b
        if t == 1:
            continue
        assert S < t <= b*S and S <= T
        assert 2*S <= d*T
        if S < T:
            assert b*S <= T
        assert d*T <= b*T < b*T+P < d*(b*T)
        j = gen.randrange(S, b*S)
        a = gen.randrange(-b//5, b//5+1)
        z = gen.choice((P-1, gen.randrange(P)))
        u = gen.randrange(D*T)
        v = z+s(z, b)+a+2-s(T+u, b)
        assert v == z+s(z, b)+a+1-s(u, b)
        assert s(j, b) == 1+s(j-S, b)
        held = int(v >= P)
        new = v-held*P
        clock = u+1-held
        assert (new-clock+a-2*(z-u+a)) % D == 0
        counts["translated whole periods"] += 1
        counts["rotated resets"] += held
        for delta in range(4):
            q = max(0, delta-1)
            assert a+1+q >= a+delta
            counts["last forcing coefficient"] += 1


def runs(counts):
    for n in range(1, 16):
        for word in product(range(2), repeat=n):
            adjacent = sum(i*j for i, j in zip(word, word[1:]))
            assert 2*sum(word) <= n+1+adjacent
            counts["indicator strings"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(123)
    data = Counter()
    for base in (4, 5, 7, 9, 13, 24, 40, 89):
        if base <= 13:
            gaps(base, rng, data)
        entering(base, rng, data)
    runs(data)
    assert data["rotated resets"] and data["shifted gap"]
    print(dict(data))
