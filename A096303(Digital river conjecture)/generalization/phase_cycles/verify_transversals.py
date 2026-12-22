"""Compare direct exits with radix-block compositions.

This checks finite algebra in CommonTransversals. No finite run proves
the unbounded rank statement.
"""

from collections import defaultdict
from functools import lru_cache

from verify_sparse_clocks import digits


def labels(b):
    m = b - 1
    while m % 2 == 0:
        m //= 2
    table = {}
    for r in range(m):
        if r in table:
            continue
        x = r
        while x not in table:
            table[x] = r
            x = 2*x % m
    return lambda x: table[x % m]


def check(b, k, size):
    D = b - 1
    label = labels(b)
    assert size < b**k

    @lru_cache(None)
    def direct(level, d):
        width = b**level
        assert d+D*level <= size < width
        # Dynamic programming on position, independently of the digit split.
        end = [0]*width
        for x in range(width-1, -1, -1):
            y = x + digits(b, x) + d
            end[x] = y-width if y >= width else end[y]
        assert max(end) < d+D*level
        assert all(label(x+d) == label(z+d+1) for x, z in enumerate(end))
        return end[:size]

    count = flats = 0
    for d in range(1, size-D*(k+1)+1):
        parent = direct(k+1, d)
        children = [direct(k, d+t) for t in range(b)]
        values = list(range(size))
        for child in children:
            values = [child[x] for x in values]
        assert values == parent

        sets = defaultdict(list)
        for x in range(size):
            sets[label(x+d)].append(x)
        for a, starts in sets.items():
            count += 1
            rank = len({parent[x] for x in starts})
            images = [{child[x] for x in range(size) if label(x+d+t) == a}
                      for t, child in enumerate(children)]
            assert all(rank <= len(image) for image in images)
            if rank == len(images[-1]):
                assert {parent[x] for x in starts} == images[-1]
            if rank == len(images[0]):
                for x in starts:
                    for y in starts:
                        assert (parent[x] == parent[y]) == (children[0][x] == children[0][y])
            for j in range(b-1):
                if len(images[j]) == len(images[j+1]) == rank:
                    assert {children[j+1][x] for x in images[j]} == images[j+1]
                    flats += 1
    return count, flats


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    counts = []
    for b in range(2, 17):
        k = 1
        while b**k <= 80:
            k += 1
        counts.append(check(b, k, 80))
    print("Label-specific rank comparisons:", sum(n for n, _ in counts))
    print("Equal-rank adjacent interfaces checked:", sum(n for _, n in counts))
