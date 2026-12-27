"""Finite sums over several horizons and the cuts of a repeated comparison."""
from collections import Counter
from random import Random

from verify_repeated_cells import translations


def shifts(b, rng, stats):
    D = b-1
    for _ in range(950):
        n = rng.randint(3, 25)
        V = b**(n-1)
        v = rng.randrange(1, b//5)
        k = min(v, 2)
        j = rng.randint(2, b//3)
        q = j+v+1
        time = b-q+k
        w = rng.randrange(time*V)
        deficit = time*V-1-w
        Z = w+j*V
        C = rng.randint(-b, b)
        d = C-v
        assert Z == (b-1-v+k)*V-1-deficit
        assert (Z+C-1-(w+C+j-1)) % D == 0
        assert C+j+1-(q-k) == d+k
        assert (q+2 <= (q+4)-k)
        assert (q-k)*V+time*V == b*V
        stats["relative deficits"] += 1


def charges(rng, stats):
    for _ in range(10000):
        b = rng.randint(100, 2000)
        K = rng.randint(5, b//12)
        W = rng.randint(K, b//3)
        length = rng.randint(3, 2*b)
        # The first low cut can be reached after at most length
        # vertices in the chosen terminating component.
        choices = min(b, length+2*K+4)
        if length >= K//2+2:
            assert choices*W <= 9*b*min(length-1, W)
            stats["late components"] += 1
        if length >= K//3+1:
            assert K <= 3*min(length, W)
            stats["early components"] += 1

    for _ in range(350):
        H, ell = rng.randint(100, 300), rng.randint(1, 30)
        excluded = set(rng.randrange(H) for _ in range(ell))
        costs = [rng.randrange(10*ell+1) for _ in range(H)]
        subtotal = sum(x for n, x in enumerate(costs) if n not in excluded)
        # Allowed orders control their own contribution. Exceptional
        # orders are never assigned a bound on the time of deletion.
        for n in excluded:
            costs[n] = 10**100
        assert sum(x for n, x in enumerate(costs) if n not in excluded) == subtotal
        assert min(costs) * (H-ell) <= subtotal
        stats["deleted orders"] += len(excluded)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    checks = Counter()
    random = Random(160)
    for base in [17, 40, 103, 205]:
        translations(base, random, checks)
        shifts(base, random, checks)
    charges(random, checks)
    print(dict(checks))
