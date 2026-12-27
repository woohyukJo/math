"""Finite, conditional checks of SaturatedRanks. No permanent splitting is assumed."""
from collections import Counter, defaultdict
from random import Random

from verify_exit_stream import cycles, digit_sum, direct


def finite(b, k, d, c):
    D = b-1
    lab, _ = cycles(b)
    m = len(lab)
    H = b**(k-1)
    J = d+D*k
    assert J+D < H

    def groups(values, drift, limit):
        out = defaultdict(set)
        for x, y in enumerate(values[:limit]):
            label = lab[(x+drift) % m]
            assert label == lab[(y+drift+1) % m]
            out[label].add(y)
        return out

    first = direct(b, d, k, H)
    natural = groups(first, d, J)
    full = groups(first, d, H)
    second = direct(b, d+1, k, H)
    parent = direct(b, d, k+1, H)
    next_natural = groups(parent, d, J+D)
    next_image = groups(parent, d, H)
    # The second-child injection follows from equality with the next natural
    # rank. Also test both inclusions when the ranks are unequal.
    for r, S in full.items():
        after = {second[x] for x in S}
        assert natural[r] <= S
        assert next_natural[r] <= next_image[r]
        assert len(next_image[r]) <= len(after) <= len(S)
        if len(next_natural[r]) == len(S):
            assert len(after) == len(S)
            c["conditional injection"] += 1
        c["inclusions"] += 1
    # The larger drift occurs in the last subblock.
    at_end = direct(b, d+D, k-1, J)
    for x in range(J):
        y = x
        while y < (b-1)*H:
            y += digit_sum(y, b)+d
        assert first[x] == at_end[y-(b-1)*H]
        c["common index"] += 1
    stream = {}
    for x, off in enumerate(first):
        assert stream.setdefault(off, parent[x]) == parent[x]
    if set(map(len, full.values())) == {1}:
        assert len(stream) == len(set(stream.values()))
    c["factorization"] += len(first)


def translate(b, rng, c):
    D = b-1
    k = 5
    Q = b**k
    for _ in range(20):
        U = rng.randrange(1, 2*b)
        a = rng.randint(1, 3*D)
        d = a+digit_sum(U, b)
        length = 1 if U < b else 2
        if a+D*(k+length) >= Q//b:
            continue
        y = U*Q
        assert (y+a-d) % D == 0
        table = direct(b, d, k, Q//b)
        for _ in range(25):
            x = rng.randrange(Q//b)
            t = y+x
            while t < y+Q:
                t += digit_sum(t, b)+a
            assert t-y-Q == table[x]
            c["prefix"] += 1
    for p in range(5, 12):
        A = rng.randrange(-b, b)
        drift = b**p-D*p-(A+D-1)
        assert (drift-2+A) % D == 0
        lab, n = cycles(b)
        m = len(lab)
        sets = defaultdict(set)
        for x in range(m):
            sets[lab[(x+drift) % m]].add((x+drift) % m)
        assert len(sets) == n and sum(map(len, sets.values())) == m
        c["representatives"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(83)
    stats = Counter()
    for radix in range(3, 12):
        for drift in range(1, 2*radix):
            finite(radix, 5 if radix <= 5 else 4, drift, stats)
        if radix < 8:
            translate(radix, rng, stats)
    print(dict(stats))
