"""Signed-order changes and collision charges on finite partial maps."""
from collections import Counter, defaultdict
from itertools import product
from random import Random


def ds(x, b):
    assert x >= 0
    value = 0
    while x:
        x, d = divmod(x, b)
        value += d
    return value


def signed(x, b, j):
    assert -b**j <= x < b**j
    return ds(x, b) if x >= 0 else (b-1)*j-1-ds(-1-x, b)


def image(G, k):
    S = set(range(len(G)))
    for _ in range(k):
        S = {G[x] for x in S if G[x] is not None}
    return S


def cycle_basin(G, x):
    for _ in G:
        x = G[x]
        if x is None:
            return False
    return True


def charges(G, K, B, stats):
    cyclic = {x for x in range(len(G)) if cycle_basin(G, x)}
    short, full = image(G, K), image(G, B)
    assert full <= short
    loss = len(G)-len((short-cyclic) | (full & cyclic))
    groups = defaultdict(set)
    for x in full:
        groups[G[x]].add(x)
    for y, S in groups.items():
        if len(S) >= 2:
            assert loss >= max(K*(len(S)-1), min(2*K, B))
            stats["merging groups"] += 1
    stats["partial functions"] += 1


def check_maps(stats):
    for n in range(1, 6):
        for G in product([None, *range(n)], repeat=n):
            for K, B in ((1, 2), (2, 3), (2, 4)):
                charges(G, K, B, stats)
    for B in (5, 8, 17, 53):
        # Two long chains to a common cycle. Each last vertex has B predecessors.
        for K in (1, B//2, B-1):
            G = [*range(1, B+1), 0, *range(B+2, 2*B+2), 0]
            charges(G, K, B, stats)
            G[B] = G[-1] = None
            charges(G, K, B, stats)
            G = [0, *range(B+1)]
            charges(G, K, B, stats)


def switches(b, rng, stats):
    D = b-1
    for _ in range(550):
        n = rng.randint(19, 48)
        a = rng.randint(-b, b)
        clock = rng.randint(-10, 0)
        lead = -clock
        e = rng.randint(0, b**5)
        z = rng.randrange(2*b) if lead else -1-e
        tag = (pow(2, lead, D)*(z+lead+a-1)) % D
        x, y = z, z
        for i in range(clock, 15):
            x1 = x+signed(x, b, n)+a-signed(i, b, n)
            y1 = y+signed(y, b, n+1)+a-signed(i, b, n+1)
            assert (x1-i-1+a-1-2*(x-i+a-1)) % D == 0
            assert (y1-i-1+a-1-2*(y-i+a-1)) % D == 0
            if i == -1:
                assert (x1+a-1) % D == tag
            if not lead and i == 0:
                assert x1 == D*n+a-2-e-ds(e, b)
            if (x < 0) == (y < 0):
                delta = signed(y, b, n)-signed(x, b, n)
                assert y1-x1 == y-x+delta+D*((y < 0)-(i < 0))
                stats["signed order shifts"] += 1
            x, y = x1, y1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen, counts = Random(147), Counter()
    check_maps(counts)
    for base in (2, 5, 8, 11, 34, 197):
        switches(base, gen, counts)
    print(dict(counts))
