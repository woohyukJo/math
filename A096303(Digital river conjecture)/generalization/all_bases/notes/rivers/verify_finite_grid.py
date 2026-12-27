"""Tests of grid cells, endpoint choices, phase groups and three local coordinates."""
from collections import Counter, defaultdict
from random import Random

from verify_grid_descent import charts, s, ext


def heights(b, rng, stats):
    for _ in range(1100):
        n = rng.randrange(4, 18)
        B, V, W = b**n, b**(n-1), b**(n-2)
        C = rng.randrange(-b//5, b//5)
        L = rng.randint(5, b)
        m = rng.randint(2, b//3)
        y = rng.randrange(-m*V, -(m-1)*V+1)
        x = y+m*V
        assert ext(y, B, b)+C+L == s(x, b)+C+L+b-1-m
        t = rng.randrange(B)
        low = rng.randrange(-B, 3*B)
        assert ext(3*B+low, b*B, b)-s(2*B+t, b) == 1+ext(low, B, b)-s(t, b)
        u = rng.randrange(1, b-m)
        z = rng.randrange(-W+1, 2*W)
        t = rng.randrange(W)
        assert s(u*W+z, b)-s((m+u)*W+t, b) == ext(z, W, b)-m-s(t, b)
        stats["three charts"] += 1


def count(rng, stats):
    for _ in range(3500):
        V = rng.randrange(2, 400)
        L = rng.randint(200, 300)
        touched = defaultdict(list)
        grid = set()
        exceptional = set()
        for _ in range(50):
            m = rng.randint(50, 110)
            phase = rng.randrange(9)
            x = rng.randint(-m*V, -(m-1)*V)
            touched[phase].append(x)
            if rng.randrange(5):
                grid.add((phase, m-rng.randrange(2)))
            else:
                # This pair already specifies the translated state.
                w = rng.randrange(1, V)
                exceptional.add((L-m, w))
        for a, z in exceptional:
            m = L-a
            assert divmod(-m*V+z, V) == (-m, z)
        h = sum(max(v)-min(v) for v in touched.values())
        assert len(grid)*V <= 3*V*len(touched)+h
        stats["grid outputs"] += len(grid)
        stats["exception union"] += len(exceptional)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    random = Random(161)
    for base in [14, 21, 51, 114, 249]:
        charts(base, random, counts)
        heights(base, random, counts)
    count(random, counts)
    print(dict(counts))
