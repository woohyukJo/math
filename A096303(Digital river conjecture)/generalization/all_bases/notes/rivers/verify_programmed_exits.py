"""Finite child ranks and visits inside an arbitrary prefix block."""
from collections import Counter, defaultdict
from random import Random

from verify_table_rows import digit_table


def check(b, k, rng, stats):
    D = b-1
    m = D//(D & -D)
    Q = b**k
    small = Q//b
    sums = digit_table(b, (b+2)*Q)

    def label(p):
        cycle = set()
        p %= m
        while p not in cycle:
            cycle.add(p)
            p = 2*p % m
        return min(cycle)

    for e in range(5):
        X = rng.randrange(2*Q, b*Q)
        U = X//Q+1
        d = e+sums[U]
        assert d+D*k < small
        first = {}
        for x in range((b+2)*Q-1, -1, -1):
            if x >= Q:
                first[x] = x-Q
            elif x+d:
                first[x] = first[x+sums[x]+d]
        # Test collapse through the next natural child.
        actual = defaultdict(set)
        child = defaultdict(set)
        for z in range(d+1+D*(k-1)):
            p = label(z+d+1)
            child[p].add(first[small+z])
        for z in range(small):
            p = label(z+d)
            actual[p].add(first[z])
        assert all(actual[p] <= child[p] for p in actual)
        stats["child inclusions"] += len(actual)

        seen = defaultdict(set)
        Y = (U+1)*Q
        out = [0]*(Y+e+D*(k+2)+2)
        for x in range(Y, len(out)):
            out[x] = x-Y
        for x in range(Y-1, -1, -1):
            if x+e:
                out[x] = out[x+sums[x]+e]
        for x in range(X+1):
            if x+e:
                p = label(x+e)
                seen[p].add(out[x])
                assert X < Y+out[x] <= X+2*Q+d+D*k
                assert label(Y+out[x]+e) == p
                stats["prefix visits"] += 1
        assert all(seen[p] <= actual[p] for p in seen)


def propagation(rng, stats):
    for _ in range(5000):
        b = rng.randrange(4, 90)
        d = rng.randrange(8, 160)
        e = rng.randrange(d-3)
        j = rng.randrange(6, 40)
        psi = j+(b**j+1)//(b-1)
        n = rng.randrange(j+d, psi)
        assert j+d-2-e <= n <= psi
        assert e+1+(b-1)*n <= b**j+d-1+(b-1)*j
        stats["propagation windows"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    random = Random(166)
    for args in [(5, 5), (7, 4), (11, 3), (14, 3), (19, 3)]:
        check(*args, random, counts)
    propagation(random, counts)
    print(dict(counts))
