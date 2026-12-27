"""Finite checks for CommonRectangle. The asymptotic choices are not sampled."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_representative_towers import labels, digits


def base_windows(stats):
    # Normalized units b/log b.  Test all endpoints of the bracket.
    for diff in [-F(1, 100), 0, F(1, 100)]:
        for beta in [F(1, 2), F(2, 3)]:
            for mass in [F(4, 100), F(12, 100)]:
                assert 0 < mass-diff < F(2, 5)*beta
                stats["window endpoints"] += 1
    for b in range(3, 135):
        D = b-1
        m = D//(D & -D)
        # Initial function for length measure is 1/2 - x.
        # Compare interval discrepancy with every fractional-part average.
        for i in range(1, m):
            cycle = {i}
            x = 2*i % m
            while x not in cycle:
                cycle.add(x)
                x = 2*x % m
            # max_{[0,j)} error, in units of 1/(m*size)
            n = len(cycle)
            ordered = sorted(cycle)
            gap = max(abs(q*m-r*n) for j, a in enumerate(ordered)
                      for q, r in ((j, a), (j+1, a+1)))
            for z in [0, 1, m//2, m-1]:
                total = sum((a+z) % m for a in cycle)
                assert abs(2*total-(m-1)*n) <= 2*gap
                stats["translations of the mean"] += 1


def ordered_ranks(gen, stats):
    for _ in range(2500):
        m = gen.randrange(1, 160)
        counts = [1]*gen.randint(1, m)
        last = None
        found = False
        for _ in range(m+2):
            if sum(counts) < m and gen.randrange(3):
                counts[gen.randrange(len(counts))] += 1
            if last and sum(last) == sum(counts):
                assert counts == last
                found = True
            last = counts.copy()
        assert found
        stats["diagonal sums"] += 1


def physical(b, k, d, stats):
    tags = labels(b)
    m = len(tags)
    B = b**k
    top = B*B
    # A shorter final cutoff suffices because all tested subblocks fit.
    if d+2*k*(b-1) >= B//b:
        return
    a = [0]*top
    for i in range(1, top):
        a[i] = a[i//b]+i % b
    f = [0]*top
    for x in reversed(range(top)):
        y = x+d+a[x]
        f[x] = f[y] if y < top else y
    for z in range(1, min(B-1, 9)):
        e = d+digits(z, b)
        g = [0]*B
        for x in reversed(range(B)):
            y = x+e+a[x]
            g[x] = g[y] if y < B else y
        for r in set(tags):
            used = {f[x] for x in range(B//b) if tags[(x+d) % m] == r}
            if not used:
                continue
            pairs = {(g[x], f[z*B+x]) for x in range(B//b)
                     if tags[(x+e) % m] == r}
            assert len(pairs) == len({x for x, y in pairs})
            assert used <= {y for x, y in pairs}
            if len(used) == len(pairs):
                assert len({y for x, y in pairs}) == len(used)
                stats["bijective partitions"] += 1
            stats["translated domains"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    rng = Random(185)
    base_windows(counts)
    ordered_ranks(rng, counts)
    for b, k in ((2, 6), (3, 5), (4, 4), (6, 3), (7, 3), (8, 3), (10, 3)):
        for d in (1, 3, 7):
            physical(b, k, d, counts)
    print(dict(counts))
