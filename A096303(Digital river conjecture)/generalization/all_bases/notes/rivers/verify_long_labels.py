"""Exact checks of valuation costs and the finite tilt used in LongLabels."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, chain
from math import gcd, lcm, prod

from verify_label_counts import order


def factors(n):
    d, data = 2, {}
    while d*d <= n:
        while n % d == 0:
            n //= d
            data[d] = data.get(d, 0)+1
        d += 1
    if n > 1:
        data[n] = 1
    return data


def carmichael(n):
    return lcm(*(p**(j-1)*(p-1)//(2 if p == 2 and j >= 3 else 1)
                 for p, j in factors(n).items()))


def power_parts(n, y):
    small = prod(q**k for q, k in factors(n).items() if q <= y)
    return small, n//small


def valuations(stats):
    for y in (3, 7, 13):
        Q = prod(p for p in range(2, y+1) if p in factors(p))
        for n in range(2, 3000):
            g = prod(gcd(p-1, Q) for p in factors(n))
            assert g*carmichael(n) <= n*Q
            stats["upper products"] += 1
        primes = [p for p in range(3, 100) if p in factors(p) and (p-1)//order(p) <= y]
        for group in combinations(primes, 4):
            small, big = zip(*(power_parts(p-1, y) for p in group))
            actual = lcm(*(order(p) for p in group))
            loss = prod(gcd(i, j) for i, j in combinations(big, 2))
            assert prod(p-1 for p in group) <= actual*prod(small)*loss
            assert actual % lcm(*big) == 0
            stats["squarefree costs"] += 1


def masses(stats):
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    for q in primes:
        for j in range(1, 15):
            x = F(1, q**j)
            assert 1-(1-x)/(q-1) == (1-F(1, q))/(1-x/q)*(1-(1-x)**2/(q-1)**2)
            stats["local factors"] += 1
    for Q in [6, 30, 210]:
        for a in range(1, 4):
            w = {p: F(1, p*gcd(p-1, Q)**a) for p in primes}
            normalizer = prod(1+x for x in w.values())
            total = 0
            moment = 0
            for subset in chain.from_iterable(combinations(primes, k) for k in range(9)):
                probability = prod(w[p] if p in subset else 1 for p in primes)/normalizer
                total += probability
                moment += probability*prod(gcd(p-1, Q) for p in subset)
                stats["weighted subsets"] += 1
            assert total == 1
            assert moment == prod(1+w[p]*gcd(p-1, Q) for p in primes)/normalizer


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    valuations(counts)
    masses(counts)
    print(dict(counts))
