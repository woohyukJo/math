"""Copies with equal drift, common colorings and transfers of intervals."""
from collections import Counter
from random import Random

from verify_cyclotomic_ranks import tiles


def digits(x, b):
    s = 0
    while x:
        x, r = divmod(x, b)
        s += r
    return s


def copies(rng, count):
    for b in (4, 7, 12, 27, 103):
        for _ in range(550):
            p, l, r = rng.randrange(3, 12), rng.randrange(1, 6), rng.randrange(1, 14)
            P = b**p
            W, big = b**l*P*P, b**(l+r)*P*P
            U, d = rng.randrange(P**4), P+rng.randint(-11, 11)
            # Boundaries where merging parts could change the partition.
            jumps = [rng.randrange(big) for _ in range(r-1)]
            chosen = []
            for t in range(r):
                start = b**t*W
                assert start+W <= big
                if not any(start < jump < start+W for jump in jumps):
                    chosen.append(start)
                x = rng.randrange(W)
                v = U*big+start+x
                d1 = d-1-digits(U, b)
                assert d1+digits(v, b) == d+digits(x, b)
                assert (v+d1-x-d) % (b-1) == 0
                count["copies"] += 1
            assert chosen
            count["constant partition"] += 1


def rainbow(T, colors):
    n = len(colors)
    return all(len({colors[(x+i) % n] for i in T}) == len(T) for x in range(n))


def transfer(n, T, E, count):
    # T+E=G. Each color t-E meets each translate of T in exactly one point.
    gamma = [None]*n
    for t in T:
        for x in E:
            assert gamma[(t-x) % n] is None
            gamma[(t-x) % n] = t
    assert rainbow(T, gamma)
    for d in range(1, n):
        f = [(i-int(i < d)) % n for i in range(n)]
        first = [gamma[y] for y in f]
        if not rainbow(T, first):
            count["excluded intervals"] += 1
            continue
        assert Counter(first) == Counter(gamma)
        assert gamma[-1] == gamma[d-1]
        if d <= len(E):
            assert all(gamma[x] == gamma[-1] for x in range(d))
            assert d < len(E)
        for j in range(n):
            active = [(j+i) % n for i in T if (j+i) % n < d]
            assert Counter(gamma[x-1] for x in active) == Counter(gamma[x] for x in active)
        count["compatible intervals"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    copies(Random(143), stats)
    for n in range(2, 15):
        for A, B in tiles(n):
            transfer(n, A, B, stats)
            transfer(n, B, A, stats)
    print(dict(stats))
