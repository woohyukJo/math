"""Exact local tests for GridDescent and SeparatingStates.

These test the identities, truncated time windows and incidence
bookkeeping, not the unspecified lower cutoff on b or n.
"""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_harmonic_holds import H, phi
from verify_repeated_cells import ext
from verify_split_rows import digits as s


def steps(y, order, a, b, length):
    B = b**order
    for t in range(length):
        y += ext(y, B, b)+a-s(t, b)
    return y


def charts(b, rng, stats):
    D = b-1
    for _ in range(300):
        n = rng.randint(4, 18)
        B, V, W = b**n, b**(n-1), b**(n-2)
        m = rng.randrange(6, b-3)
        d = rng.randrange(1, b-m)
        L = d+m
        C = rng.randrange(-b, b)
        j = rng.choice((m, m-1))
        x = rng.randrange(-V+1, j*V)
        y = x-j*V
        assert ext(y, B, b) == D-j+ext(x, V, b)
        assert (y+L-x-L-D+j) % D == 0
        i = rng.randrange(1, b-m)
        w = rng.randrange(-W+1, 2*W)
        y = i*W+w
        t = rng.randrange(W)
        assert 0 < y < V
        assert ext(y, B, b)+C+L-s((m+i)*W+t, b) == ext(w, W, b)+C+d-s(t, b)
        assert (y+C+L-(m+i)*W-w-C-d) % D == 0
        y = rng.randrange(B)
        t = rng.randrange(V)
        assert ext(y, B, b)-s(V+t, b) == ext(y-V, V, b)-s(t, b)
        assert (B-1)//D == V+(V-1)//D
        p = rng.randrange(1, D)
        assert pow(2, (B-1)//D, D)*p % D == pow(2, (V-1)//D, D)*(pow(2, V, D)*p % D) % D
        stats["local charts"] += 1


def trajectories(b, n, rng, stats):
    B, V, W = b**n, b**(n-1), b**(n-2)
    for trial in range(12):
        m = rng.randrange(6, 9)
        # Small illustrative parameters, with no assumption that C is
        # the raised threshold or that the starting phase is nonzero.
        d = 1
        C = 0
        L = d+m
        y = -m*V+([0, 1, V, V-1, rng.randrange(V+1), rng.randrange(V+1)][trial % 6])
        path = [y]
        for t in range(2*V):
            path.append(path[-1]+ext(path[-1], B, b)+C+L-s(t, b))
        for i in range(1, b-m):
            start = (m+i)*W
            if not all(0 <= a < V for a in path[start:start+W]):
                stats["small-order W chart exits"] += 1
                continue
            w = path[start]-i*W
            w = steps(w, n-2, C+d, b, W)-W
            assert path[start+W] == w+(i+1)*W
            stats["full W cells"] += 1
        if all(0 <= a < B for a in path[V:2*V]):
            assert path[2*V] == V+steps(path[V]-V, n-1, C+L, b, V)
            stats["full V cells"] += 1
        else:
            stats["small-order V chart exits"] += 1


def clocks(b, rng, stats):
    D = b-1
    for _ in range(300):
        V = b**rng.randint(3, 11)
        B = b*V
        p = rng.randrange(1, b//3)
        l = rng.randrange(3, b//3+1)
        v = rng.randrange(1, b//4)
        k = min(2, v)
        C = rng.randrange(-b//6, b//6+1)
        y = rng.randrange(l*V, B)
        assert y+p*V == y-l*V+(p+l)*V
        assert s(y, b)+C+p == s(y-l*V, b)+C+p+l
        for extra in (0, 1):
            q = p+v+extra
            assert q+1 <= q+l-k
            assert C+p+l+b-l-1-q == C-v+D-extra
            assert (l+1)*V//b+1 < V
            stats["translated windows"] += 1


def incidence(rng, stats):
    centers = []
    for index in range(1, 5):
        X = 1+F(index, 12)
        j = int(1/(X-1))
        star = H[j]+1-j*(X-1)-X
        assert star > 0 and phi(X+star) == X-1
        centers.append(star)
    assert all(x > y for x, y in zip(centers, centers[1:]))
    for _ in range(120):
        # Each parent uses one exact child value at each of four
        # indices. Assign at most three translated labels to each.
        N = rng.randint(1, 200)
        R = rng.randint(0, N)
        edges = Counter()
        for i in range(4):
            permutation = list(range(N-R))
            rng.shuffle(permutation)
            for j in permutation:
                edges[i, j//3] += 1
        assert all(count <= 3 for count in edges.values())
        assert 4*N <= 3*len(edges)+4*R
        stats["incidence"] += 1
        current = rng.randrange(1 << 120)
        cap = rng.randrange(500)
        for _ in range(360):
            current = (3*current+cap)//4
        assert current <= cap
        stats["contraction"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(120)
    counts = Counter()
    for base in (12, 17, 19, 22, 32, 65, 103, 10**9+1):
        charts(base, gen, counts)
        clocks(base, gen, counts)
        if base < 35:
            trajectories(base, 4, gen, counts)
    assert counts["full V cells"] > 10
    assert counts["full W cells"] > 50
    incidence(gen, counts)
    print(dict(counts))
