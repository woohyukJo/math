"""Check successive changes of coefficient and averaging in LayerCounts."""

from collections import Counter
from random import Random

from verify_critical_passages import s


def prefixes(b, rng, stats):
    B = b**4
    D = b-1
    for _ in range(100):
        depth = rng.randrange(1,b//4)
        c = rng.randrange(-b//4,b//5)
        steps = [rng.choice((2,3)) for _ in range(depth)]
        x = rng.randrange(sum(i-1 for i in steps)*B,b*B)
        t = rng.randrange(sum(steps)*B,b*B)
        first = x+s(x,b)+c+depth-s(t,b)
        tag = (x-t+c+depth-1) % D
        prefix = 0
        for k,j in enumerate(steps):
            x -= (j-1)*B
            t -= j*B
            prefix += (j-1)*B
            a = c+depth-k-1
            assert x+s(x,b)+a-s(t,b)+prefix == first
            assert (x-t+a-1) % D == tag
            stats["prefix reductions"] += 1


def ranks(rng, stats):
    # A deterministic remaining walk from each high record. At most
    # twice the lower count can enter by one of the two low cuts.
    for _ in range(60):
        layers = rng.randint(2,5)
        turns = rng.randint(6,15)
        u = rng.randint(1,5)
        counts = [rng.randrange(5,21) for _ in range(layers)]
        costs = [0]*layers
        total = [0]*layers
        initial = counts[:]
        for n in range(turns):
            new = []
            lower = u
            for i,m in enumerate(counts):
                lost = {x for x in range(m) if rng.randrange(4) == 0}
                survivors = [x for x in range(m) if x not in lost]
                image = {rng.randrange(m+1) for x in survivors}
                additional = rng.randrange(min(2*lower,lower+m-len(image))+1)
                out = len(image)+additional
                assert out <= m+lower
                assert len(lost) <= m-out+2*lower
                new.append(out)
                costs[i] += len(lost)
                total[i] += 2*lower
                lower += m
                stats["counts"] += 1
            counts = new
        for i in range(layers):
            assert costs[i] <= initial[i]-counts[i]+total[i]
            stats["telescoping bounds"] += 1


def runs(rng, stats):
    for g in range(1,90):
        for N in (1, 5, g, g+1, 3*g+2):
            v = [rng.randrange(10) for _ in range(g)]
            best = [min(v[(r+j) % g] for j in range(N)) for r in range(g)]
            threshold = max(best)
            if N >= g:
                assert threshold == min(v)
            for r in range(g):
                window = [v[(r+j) % g] for j in range(N)]
                assert 0 in window or any(1 <= a <= threshold for a in window)
                stats["rotation windows"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rand = Random(55)
    tally = Counter()
    for base in range(12,50):
        prefixes(base,rand,tally)
    ranks(rand,tally)
    runs(rand,tally)
    print(dict(tally))
