"""Integer checks for LargeDeficits. No cutoff is tested by extrapolation."""

from collections import Counter
from random import Random

from verify_critical_passages import s


def local(b, rng, stats):
    D = b-1
    for r in (1, 2, 3):
        n, d = r+4, b//2
        A, B = b**(n-r-1), b**n
        L = d*A
        assert 2*b**r*L <= B
        for _ in range(200):
            y = rng.randrange(L)
            z = y-L
            t = rng.randrange(B)
            c = rng.randrange(-b//5, b//5+2)
            out = z+D*n+c-s(-1-z,b)-s(t,b)
            coeff = c+D*(r+1)-d+1
            assert out+L == y+s(y,b)+coeff-s(t,b)
            stats["negative windows"] += 1
        for p in range(n-r-2,n):
            A0 = b**p
            for t in (0, 1, A0-1, A0, (b-1)*A0-1):
                assert c+1-s(t+A0,b) == c-s(t,b)
                stats["stripped clocks"] += 1


def measure(fn, b, stats):
    def image(nodes):
        return {fn[x] for x in nodes if fn[x] >= 0}

    longest = 0
    cycles = set()
    for seed in range(len(fn)):
        chain = {}
        x = seed
        while x >= 0 and x not in chain:
            chain[x] = len(chain)
            x = fn[x]
        size = len(chain) if x < 0 else chain[x]
        longest = max(longest, size)
        if x >= 0:
            cycles.update(i for i in chain if chain[i] >= size)
    first = image(range(len(fn)))
    later = first
    for _ in range(b-3):
        later = image(later)
    assert cycles <= later <= first
    assert len(first)-len(later) >= min(b-3,max(0,longest-1))
    if longest <= b-2:
        assert later == cycles
        stats["periodic images"] += 1
    if longest >= b-2:
        stats["full losses"] += 1
    stats["partial maps"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(46)
    tally = Counter()
    for base in range(4, 30):
        local(base, gen, tally)
        for size in (base, 2*base, 4*base):
            measure(list(range(-1, size-1)), base, tally)
            measure([(x+1) % size for x in range(size)], base, tally)
            for _ in range(10):
                measure([gen.randrange(-1, size) for x in range(size)], base, tally)
    print(dict(tally))
