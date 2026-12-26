"""Exact identities for LowerTerminal, NearPhaseCount and TypicalRadices."""

from collections import Counter
from itertools import product
from math import gcd
from random import Random

from verify_critical_passages import s


def sigma(x, b, h):
    return s(x, b) if x >= 0 else (b-1)*h-1-s(-1-x, b)


def shifted(b, rng, stats):
    h = 6
    D = b-1
    P, Q = b**h, b**(h-1)
    for _ in range(320):
        a = rng.randint(-b//4, b//4)
        j = rng.randrange(b)
        for x in (rng.randrange(-P, P-j), -1, -P, P-j-1):
            z = x+j
            gain = sigma(x, b, h)+j-sigma(z, b, h)
            assert gain >= 0 and gain % D == 0
            t = rng.randrange(P)
            assert z-t+a-j-1 == x-t+a-1
            stats["signed lifts"] += 1

        j = rng.randrange(1, b)
        u, y = rng.randrange(-Q, Q), rng.randrange(-Q, Q)
        true = j*Q+y+s(j*Q+y, b)+a-s(j*Q+u, b)
        local = y+sigma(y, b, h-1)+a-sigma(u, b, h-1)
        assert true == j*Q+local
        stats["common order"] += 1

        t = rng.randrange(P)
        assert 1+s(t, b)-s(t+1, b) >= 0
        assert (1+s(t, b)-s(t+1, b)) % D == 0
        assert y-(t+1)+(a+1)-1 == y-t+a-1
        stats["one clock later"] += 1

        q = rng.randrange(1, b-3)
        gap = rng.randrange(b-q-1)
        H = (q+1+gap)*Q
        x = rng.randrange(P-H)
        assert s(H+x, b)+a-q-1 == s(x, b)+a+gap
        stats["later spatial pivot"] += 1

        first = rng.randrange(2, b-1)
        d = rng.randrange(first+1, b+1)
        rel = rng.randrange((d-first)*Q)
        assert d*Q-1-(rel+(first-1)*Q) == Q+(d-first)*Q-1-rel
        stats["restored terminal differences"] += 1


def prime_factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def supported(stats):
    for b in range(2, 2001):
        m = b-1
        while m % 2 == 0:
            m //= 2
        phi = sum(gcd(i, m) == 1 for i in range(m))
        primes = set(prime_factors(b))
        G, residue = 1, phi
        while gcd(b, residue) > 1:
            t = gcd(b, residue)
            residue //= t
            G *= t
        test = 1
        for q in prime_factors(m):
            t = (b-1)//q
            for p in primes:
                r = q-1
                while r % p == 0:
                    assert (t+1) % p == 0
                    test *= p
                    r //= p
                    stats["order factors"] += 1
        assert G == test


def binary_cells(stats):
    for N in range(3, 10):
        k = N.bit_length()
        for bits in product((0, 1), repeat=N+k):
            values = [int(''.join(map(str, bits[j:j+k])), 2) for j in range(N)]
            errors = []
            for l in range(1, k+1):
                counts = Counter(v >> (k-l) for v in values)
                errors.append(max(abs(counts[a]*2**k-(N << (k-l)))
                                  for a in range(2**l)))
            # All discrepancies here are multiplied by N*2**k.
            cum = 0
            for a in range(2**k):
                assert abs(cum*2**k-a*N) <= sum(errors)
                cum += values.count(a)
            stats["dyadic decompositions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    rand = Random(63)
    for radix in range(5, 45):
        shifted(radix, rand, tally)
    supported(tally)
    binary_cells(tally)
    print(dict(tally))
