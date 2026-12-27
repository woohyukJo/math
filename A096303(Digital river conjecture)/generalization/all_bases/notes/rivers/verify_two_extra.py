"""Integer inequalities in TwoExtra. Large-base conclusions use hand estimates."""
from collections import Counter
from fractions import Fraction as F
from random import Random


def floors(stats):
    for b in range(3, 4000):
        D = b-1
        m = D//(D & -D)
        cap = (5*m)//(2*b)
        assert cap <= (1 if b % 2 else 2)
        if b % 4 == 1:
            assert cap == 0
        seen = set()
        n = 0
        for i in range(m):
            if i in seen:
                continue
            x = i
            length = 0
            while x not in seen:
                seen.add(x)
                x = 2*x % m
                length += 1
            assert x == i
            n += length+(5*length)//(2*b)
        assert m <= n <= m+cap
        stats["cycles"] += 1


def positions(gen, stats):
    for _ in range(3600):
        K = gen.randrange(200, 1400)
        e = gen.randrange(2, K//22+1)
        origin = 2*K+gen.randrange(e)
        center = gen.randrange(80*K//100, 89*K//100)
        value = origin-2*(center-1)+gen.randint(-e, e)
        # The same record has floor in [value-1, value+1].
        possible = [j for j in range(80*K//100, 89*K//100+1)
                    if abs(value-(origin-2*(j-1))) <= e+1]
        assert center in possible and len(possible) <= e+2
        stats["one record"] += 1


def lengths(gen, stats):
    for b in range(2100, 25000, 7):
        lo = (5*b+999)//1000
        hi = (410*b)//1000
        assert 1000*(hi-lo+1) >= 404*b
        C = -(84*b)//1000+1
        assert 1000*(C-hi+b-2) > 505*b
        # margin U-1/2 + eta <= 1/1000
        assert 2000*b-501*b-1000*(-7*b//1000-lo+b-2) > 1000*lo+505*b
        ell = gen.randint(1, b-1)
        total = ell+ell//110
        assert total//(hi-lo+1) <= (5*ell)//(2*b)
        stats["full width"] += 1
    for _ in range(400):
        b = gen.randint(90, 600)
        ell = gen.randint(1, b-1)
        qset = list(range(b//200, (410*b)//1000+1))
        failures = Counter(gen.choice(qset+[None]) for _ in range(ell+5))
        assert sum(failures[q] for q in qset) <= ell+5
        assert min(failures[q] for q in qset)*len(qset) <= ell+5
        stats["one failure each"] += 1
    assert F(101, 100)/F(404, 1000) == F(5, 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(178)
    counts = Counter()
    floors(counts)
    positions(rng, counts)
    lengths(rng, counts)
    print(dict(counts))
