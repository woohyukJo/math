"""Finite checks for the modular observation and rank formulas."""
from collections import Counter
from itertools import product
from math import gcd, lcm, prod
from random import Random

from verify_cyclotomic_ranks import levels, primary, tiles


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def fibers(n, S, E, stats):
    r = prod(p for p, t in S)
    top = lcm(*(p*t for p, t in S))
    assert n == len(E)*r and top % r == 0 and n % top == 0
    for d in divisors(n):
        seen = prod(p for p, t in S if d % (p*t) == 0)
        bound = n*seen//(d*r)
        assert max(Counter(x % d for x in E).values()) <= bound
        assert (2*seen > r) == (d % top == 0)
        stats["class bounds"] += 1


def exact(n, S, stats):
    vec = [tuple(x//t % p for p, t in S) for x in range(n)]
    colors = set(vec)
    assert len(colors) == prod(p for p, t in S)
    for d in divisors(n):
        seen = prod(p for p, t in S if d % (p*t) == 0)
        for i in range(d):
            frequencies = Counter(vec[i::d])
            assert set(frequencies.values()) == {n*seen//(d*len(colors))}
            stats["sharp fibers"] += 1


def rank(rows, prime):
    basis = {}
    for r in rows:
        v = r[:]
        for i in range(len(v)):
            if v[i] % prime == 0:
                continue
            if i in basis:
                v = [(x-y*v[i]) % prime for x, y in zip(v, basis[i])]
            else:
                inv = pow(v[i], -1, prime)
                basis[i] = [x*inv % prime for x in v]
                break
    return len(basis)


def cuts(n, rng, stats):
    ds = divisors(n)
    for _ in range(16):
        moduli = rng.choices(ds, k=rng.randint(2, 6))
        shifts = [rng.randrange(n) for _ in moduli]
        tuples = {tuple((x+a) % d for a, d in zip(shifts, moduli)) for x in range(n)}
        assert len(tuples) == lcm(*moduli)
        j = rng.randint(1, len(moduli)-1)
        left = sorted({z[:j] for z in tuples})
        right = sorted({z[j:] for z in tuples})
        matrix = [[int(a+b in tuples) for b in right] for a in left]
        p, q = lcm(*moduli[:j]), lcm(*moduli[j:])
        assert len(left) == p and len(right) == q
        assert gcd(p, q) == prod(a for a, t in levels(n)
                                 if p % (a*t) == q % (a*t) == 0)
        for prime in (2, 3, 7):
            assert rank(matrix, prime) == gcd(p, q)
            stats["ranks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen, counts = Random(144), Counter()
    for n in range(2, 17):
        I = levels(n)
        for A, B in tiles(n):
            S = primary(A, I)
            fibers(n, S, B, counts)
            fibers(n, I-S, A, counts)
    for n in range(2, 65):
        axes = sorted(levels(n))
        for bits in product((0, 1), repeat=len(axes)):
            exact(n, [a for a, included in zip(axes, bits) if included], counts)
        cuts(n, gen, counts)
    print(dict(counts))
