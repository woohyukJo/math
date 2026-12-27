"""Finite checks of the cuts and scale counts in SparseColors.md."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from random import Random

from verify_cyclotomic_ranks import hits, levels, primary, tiles


def proposed(bad, s):
    start, blocks = 0, []
    for row in bad:
        remaining = [i for i in range(start, len(row)) if row[i]]
        if len(remaining) < s:
            return blocks+[(start, len(row))], False
        end = remaining[s-1]+1
        blocks.append((start, end))
        start = end
    return blocks, True


def min_skips(bad):
    # Minimum number of bad sites over all choices of nondecreasing labels.
    costs = [0]*len(bad)
    for column in zip(*bad):
        costs = [min(costs[:i+1])+bit for i, bit in enumerate(column)]
    return min(costs)


def cuts(stats):
    for t, n in [(1, 8), (2, 7), (3, 5), (4, 4)]:
        actual = [(*ends, n) for ends in combinations(range(1, n), t-1)]
        for bits in product((0, 1), repeat=t*n):
            bad = [bits[j*n:(j+1)*n] for j in range(t)]
            optimum = min_skips(bad)
            for s in [1, 2, 3]:
                blocks, done = proposed(bad, s)
                if not done:
                    cost = sum(sum(row[a:b]) for row, (a, b) in zip(bad, blocks))
                    assert blocks[-1][1] == n and optimum <= cost < t*s
                    stats["chains after skips"] += 1
                    continue
                for ends in actual:
                    j = next(i for i, (_, b) in enumerate(blocks) if ends[i] >= b)
                    a, b = blocks[j]
                    assert (j == 0 or ends[j-1] <= a) and b <= ends[j]
                    assert sum(bad[j][a:b]) == s
                    stats["blocks forced by endpoints"] += 1


def irregular(rng, stats):
    for _ in range(5000):
        b, M, ell = rng.randrange(3, 70), rng.randrange(2, 17), rng.randrange(2, 80)
        seq = [b**j for j in range(1, 61)]
        jumps = [rng.choice(seq)*rng.randint(1, 4*M) for _ in range(ell-1)]
        overlaps = [sum(P <= 4*M*x and x <= 4*M*P for P in seq) for x in jumps]
        bound = 1
        while b**bound <= 16*M*M:
            bound += 1
        assert max(overlaps) <= bound
        changes = sum(any(P <= 4*M*x and x <= 4*M*P for x in jumps) for P in seq)
        assert changes <= (ell-1)*bound
        stats["irregular counts"] += 1


def order_tests(stats):
    for n in range(2, 18):
        I = levels(n)
        tests = {}
        for v in range(1, n):
            order = n//gcd(n, v)
            if len({p for p, t in levels(order)}) == 1:
                p = next(iter(levels(order)))[0]
                t = max(t for q, t in I if q == p)*p//order
                assert hits(v, I) == {(p, t)}
                tests[order] = (p, t)
        assert set(tests.values()) == I
        for A, B in tiles(n):
            for T in (A, B):
                S = primary(T, I)
                assert (len(T) == 1) == S.isdisjoint(tests.values())
                stats["sets of orders"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    cuts(counts)
    irregular(Random(149), counts)
    order_tests(counts)
    print(dict(counts))
