"""Exact identities for RepeatedCells and HarmonicGrid.

These checks concern signed arithmetic, the absence of a hold in G,
and deterministic counts. They do not estimate a limiting density.
"""
from collections import Counter
from random import Random

from verify_split_rows import digits as s


def ext(x, P, b):
    return x//P+s(x % P, b)


def translations(b, gen, stats):
    D = b-1
    for _ in range(360):
        n = gen.randint(5, 19)
        B = b**n
        R = B//b
        a = gen.randrange(-b, b)
        t = gen.randrange(B)
        for y in (gen.randrange(-B, 0), gen.randrange(2*B)):
            assert ext(B+y, B, b) == 1+ext(y, B, b)
            stats["next pivot"] += 1
        v = gen.randint(1, b-2)
        y = gen.randrange(-(v+1)*R, 0)
        q = y+(v+1)*R
        assert y+ext(y, B, b)+a+1+(v+1)*R == q+s(q, b)+a+D-v
        stats["early activation"] += 1
        for k in (1, 2):
            x = k*B-1-gen.randrange(B)
            out = x+ext(x, B, b)+a-s(t, b)
            r = k*B-1-x
            assert k*B-1-out == r+s(r, b)-a-(k-1)-s(B-1-t, b)
            stats["reversed wait"] += 1
        l = gen.randint(1, b-2)
        z = gen.randrange(l*R, B)
        assert s(z, b)+a == s(z-l*R, b)+a+l
        c = gen.randint(-b, b)
        j = gen.randrange(1, b)
        gap = gen.randrange(b-j-1) if j < b-1 else 0
        q = j+1+gap
        A = c+gap+j
        assert A+l+(b-l-1)-q == c+D-1
        stats["common value"] += 1


def physical(b, gen, stats):
    D = b-1
    for _ in range(120):
        n = gen.randint(3, 9)
        B = b**n
        P = b*B
        m = gen.randrange(2, b-3)
        i = gen.randrange(2, b-m)
        t = (m+i)*B+gen.randrange(B)
        x = gen.randrange(-B+1, 3*B)
        y = (i-1)*B+x
        assert 0 <= y < P
        A = gen.randrange(-b, b)
        d = P-D*(n+1)-A
        X = (t+1)*P-1-y
        Xout = X+s(X, b)+d
        v = t-(m+i)*B
        a = A-m-1
        assert (x-v+a-1-y+t-A+1) % D == 0
        out = x+ext(x, B, b)+a-s(v, b)
        assert (t+2)*P-1-((i-1)*B+out) == Xout
        stats["physical conversion"] += 1
        if i < b-m-1:
            assert i*B+(out-B) == (i-1)*B+out
        assert P-1-((b-m-1)*B+x) == (m+1)*B-1-x
        stats["first offset"] += 1


def chain(b, gen, stats):
    for _ in range(200):
        size = 5*b
        # Low and absorbing high at 0 and size+3. Each path reaching
        # size, size+1 or size+2 has at most three remaining choices.
        edges = [0]+[gen.randrange(size+1) for _ in range(size-1)]
        edges += [size+1, size+2, size+3, size+3]
        root = gen.randint(1, 2*b)
        for j in range(root, root+b+1):
            edges[j] = j+1
        edges[root+b+1] = size
        used = {}
        for i in range(size):
            trail = []
            prev = set()
            while i not in prev and 0 < i < size:
                trail.append(i)
                prev.add(i)
                i = edges[i]
            if i == size and len(trail) >= b//3:
                assert len(trail) == len(set(trail))
                for v in trail[1:-1]:
                    used.setdefault(v, set()).update((i, edges[i], edges[edges[i]]))
        assert used and max(map(len, used.values())) <= 3
        stats["terminal chains"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(94)
    counts = Counter()
    for base in (7, 9, 12, 19, 36, 64, 101, 10**14+1):
        translations(base, rng, counts)
        physical(base, rng, counts)
        if 24 < base < 1000:
            chain(base, rng, counts)
    print(dict(counts))
