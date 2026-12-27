"""Arithmetic of the prefix and the drift range in LinearDrifts."""
from collections import Counter
from functools import lru_cache
from random import Random

from verify_split_rows import digits as s


def terminal_prefix(b, weight, length):
    assert 1 <= weight <= (b-1)*length
    q, r = divmod(weight, b-1)
    value = (r+1)*b**q-1
    assert 0 < value < b**length and value % b
    assert s(value, b) == weight and s(value-1, b) == weight-1
    return value


def small_orbits(b, stop, counts):
    D = b-1
    m = D//(D & -D)

    @lru_cache(None)
    def cycle(phase):
        v = 2*phase % m
        r = phase
        while v != phase:
            r = min(r, v)
            v = 2*v % m
        return r

    def offsets(a, k, size):
        B = b**k
        assert size <= B
        image = set()
        for x in range(size):
            y = x
            while y < B:
                y += s(y, b)+a
            z = y-B
            assert 0 <= z < a+D*k
            assert cycle((z+a+1) % m) == cycle((x+a) % m)
            image.add(z)
        return image

    for k in range(3, stop+1):
        for a in range(1, 6):
            J = a+D*k
            if J > b**(k-1):
                continue
            old = offsets(a, k, J)
            child = offsets(a+1, k-1, a+1+D*(k-1))
            parent = offsets(a, k, b**(k-1))
            assert old <= parent and len(parent) <= len(child)
            counts["second child"] += 1
            for u in range(1, k):
                if J >= b**u:
                    continue
                for weight in range(1, D*(k-u)+1):
                    q = terminal_prefix(b, weight, k-u)
                    bigger = offsets(a+weight, u, a+weight+D*u)
                    assert len(old) <= len(bigger)
                    if weight == D*(k-u):
                        assert old <= bigger
                        counts["last subblock"] += 1
                    assert q*b**u >= J
                    counts["prefix ranks"] += 1


def windows(b, gen, counts):
    D = b-1
    for _ in range(460):
        u0 = gen.randint(7, 35)
        k = gen.randint(b**(u0-1)+1, b**u0)
        h = 0
        P = 1
        d = gen.choice((0, 1, k-(b+2)*u0, gen.randrange(k-(b+2)*u0+1)))
        while P*P < k or P-D*h-b-2 < d+1:
            h += 1
            P *= b
        for A in (78*b//100, 80*b//100+1):
            u = 2*h+2
            drift = P-D*h-A-1
            test_J = drift+D*u
            assert d+1 < drift
            assert test_J <= d+1+D*(k-1) < b**u
            assert drift-1 < drift and test_J <= drift-1+D*(u+2) < b**u
            counts["linear band"] += 1
            for J in (P+D*h+10*b, 2*P, 2*P+1):
                max_d = P-D*h-10*b
                a = max_d-(max_d-J-1) % D
                w = (J+1-a)//D
                assert w >= u+2 and a+1 < drift
                for c in (a-1, a):
                    assert test_J <= c+1+D*(w-1) < b**u
                assert a+1+D*(2*P-1) < b**u
                counts["common inputs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(121)
    stats = Counter()
    for base, length in ((3, 6), (4, 5), (6, 4), (7, 4), (8, 4), (10, 4)):
        small_orbits(base, length, stats)
    for base in (4, 9, 17, 32, 100, 109, 1024, 10**8+1):
        windows(base, rng, stats)
    print(dict(stats))
