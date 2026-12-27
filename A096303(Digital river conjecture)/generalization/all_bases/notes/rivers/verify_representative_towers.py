"""Reproducible checks of the finite rank and residue arguments."""
from collections import Counter
from random import Random


def digits(n, b):
    s = 0
    while n:
        n, low = divmod(n, b)
        s += low
    return s


def labels(b):
    D = b-1
    m = D//(D & -D)
    def orbit(i):
        v = {i % m}
        x = 2*i % m
        while x not in v:
            v.add(x)
            x = 2*x % m
        return min(v)
    return [orbit(i) for i in range(m)]


def rank_chain(b, k, d, stats):
    tag = labels(b)
    m = len(tag)
    D = b-1
    B = b**k
    weights = [digits(i, b) for i in range(b*B)]
    def exit(a, q, x):
        while x < q:
            x += weights[x]+a
        return x-q
    def images(a, q, inputs):
        t = {v: set() for v in tag}
        for x in inputs:
            t[tag[(x+a) % m]].add(exit(a, q, x))
        return t
    if d+1+D*(k-1) > B//b or d-1+D*(k+1) > B//b:
        return
    domain = range(d-1+D*(k+1))
    L = images(d-1, b*B, domain)
    U = images(d+1, B//b, range(d+1+D*(k-1)))
    middle = images(d, B, range(B//b))
    S = images(d-1, B, domain)
    reps = images(d, B, range(m))
    for a in set(tag):
        used = {exit(d, B, x) for x in S[a]}
        assert all(x < B//b and tag[(x+d) % m] == a for x in S[a])
        assert used <= middle[a]
        assert len(L[a]) <= len(used) <= len(middle[a]) <= len(U[a])
        if used <= reps[a] and len(L[a]) == len(U[a]):
            assert reps[a] == middle[a]
            stats["all representatives"] += 1
        stats["rank chains"] += 1


def residues(stats):
    for b in range(3, 72):
        D = b-1
        P = b**3
        assert len({D*h % P for h in range(P)}) == P
        for C in range(-b//6, b//6+1):
            d = P-3*D-C-D+1
            assert (d+C-2) % D == 0
            h = 2*P+33
            assert (b**(h % 4)+D*h-C-d+1) % D == 0
            stats["modular drift"] += 1


def deletion(gen, stats):
    for _ in range(2500):
        width = gen.randint(1, 110)
        cap = gen.randint(1, 35)
        # All U(d) <= L(d+3) and 1 <= L(d) <= U(d) <= cap.
        values = sorted(gen.randint(1, cap) for _ in range(width+4))
        bad = [i for i in range(width) if values[i] < values[i+3]]
        spaced = []
        while bad:
            a = bad[0]
            spaced.append(a)
            bad = [d for d in bad if d >= a+3]
        assert len(spaced) < cap
        assert sum(values[i] < values[i+3] for i in range(width)) <= 3*len(spaced)
        stats["spaced failures"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    count = Counter()
    for b, k in ((2, 7), (3, 5), (4, 5), (6, 4), (7, 4), (8, 4),
                 (10, 4), (12, 3), (14, 3), (18, 3)):
        for d in range(2, min(b*b, 17)):
            rank_chain(b, k, d, count)
    residues(count)
    deletion(Random(184), count)
    print(dict(count))
