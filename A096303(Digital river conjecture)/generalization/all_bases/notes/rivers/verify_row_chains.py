"""Finite examples and consistency checks for RowChains.md.

The trial coefficients are not asserted to be the asymptotic thresholds.
"""
from collections import Counter
from itertools import product
from random import Random

from verify_table_rows import digit_table, exit_block


def lower_clock(b, p, B, last, stats):
    D, P, H = b-1, b**p, (b-1)*p
    sums = digit_table(b, (last+1)*P)
    for q, x in product(range(1, last+1), [0, 1, H//2, H, H+1, H+3]):
        # The top prefix has final digit b-q and digit sum b-q+2.
        k = 2*b+b-q
        d = P-H-B-sums[k]
        y = H+B-1-x-sums[x]
        z = k*P**2+x
        right = (k+q)*P**2
        z += d+sums[k]+sums[x]
        clock = 0
        while z < right:
            assert -P <= y < P
            assert z == k*P**2+(clock+1)*P-1-y
            prefix, low = divmod(z, P**2)
            assert sums[prefix] == sums[k]+prefix-k
            z += d+sums[prefix]+sums[low//P]+sums[low % P]
            if y >= 0:
                y += sums[y]+B-sums[clock]
                stats["positive steps"] += 1
            else:
                assert clock+1 < q*P
                y += H+B-sums[clock+1]-sums[-1-y]
                stats["negative steps"] += 1
            assert y < P  # no holds for these trial inputs
            clock += 1
        assert z == k*P**2+(clock+1)*P-1-y
        assert clock in (q*P-1, q*P)
        assert (clock == q*P-1) == (z-right < P//2)
        assert (clock+1)-int(z-right >= P//2) == q*P
        stats["unbroken clocks"] += 1


def rise(b, p, C, stats):
    P, H = b**p, p*(b-1)
    sums = digit_table(b, P)
    for side in [0, 1]:
        for x in ([P-H, P-1, P, P+H] if side else [0, 1, b, H, P//b]):
            total = 0
            for k in [2, 1, 0]:
                steps, x = exit_block(x, P-H-C-k, P, sums)
                total += steps
            assert total == 3*(P+1)-side
            stats["three-block counts"] += 1


def lift(v, slow):
    """Orbit data are periodic, lift output to the integers."""
    g = len(v)
    def value(i):
        h = next(j for j in range(max(v)+1) if v[(i+j+1) % g] <= j)
        r = (i+h+1) % g
        e = int(v[r] == h and slow[r])
        return i+h+e
    return value


def profiles(rng, stats):
    for _ in range(3000):
        g = rng.randrange(1, 25)
        v = [rng.randrange(7) for i in range(g)]
        slow = [rng.randrange(2) for i in range(g)]
        f = lift(v, slow)
        # Choose P a high power of a multiple of g, with unit part u.
        b = 100*g
        u = rng.choice([3, 7, 11, 13])
        while b % u == 0:
            u += 2
        P, D, ell = b**rng.randrange(3, 10), b-1, u*g
        t = rng.randrange(3, 21)
        for i in range(g):
            assert f(i) <= f(i+1) and f(i+g) == f(i)+g
            at = i
            j = 1
            while j <= v[(at+P+1) % g]:
                at = (at+P+1) % ell
                j += 1
            r = (at+P+1) % g
            q = D-t-j+1
            assert q > 0
            at += q*P+int(j == v[r]+1 and slow[r])
            at += t*(P+1)
            assert (at-f(i)-D*P-t) % ell == 0
            stats["orbit comparisons"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for args in [(11, 3, 0, 2), (13, 3, -1, 2), (18, 3, 0, 3), (22, 3, -2, 2)]:
        lower_clock(*args, counts)
    for args in [(11, 4, 1), (22, 4, 1), (30, 3, 1), (39, 3, 0)]:
        rise(*args, counts)
    profiles(Random(150), counts)
    print(dict(counts))
