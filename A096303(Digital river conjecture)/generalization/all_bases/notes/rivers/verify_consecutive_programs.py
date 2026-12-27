"""Unseparated final drifts, common threshold moves, and boundary placement."""
from collections import Counter
from random import Random

from verify_split_rows import digits


def moves(b, rng, stats):
    D = b-1
    F = lambda x: x+digits(x, b)
    for _ in range(100):
        d = 1+D*rng.randrange(3000, 6000)
        n = rng.randint(2, 6)
        values = [rng.randrange(4*b) for i in range(n)]
        shifts = [D*(i+2) for i in range(n)]
        # Begin with an equal pair of tested values despite different shifts.
        values[0], values[1] = D, 0
        shifts[0] = D
        shifts[1] = shifts[0]+F(D)
        assert len(set(shifts)) == n
        assert F(values[0])+shifts[0] == F(values[1])+shifts[1]
        weights = [0]*n
        targets = [rng.randint(1, 5) for i in range(n)]

        def tested():
            return [F(x)+t for x, t in zip(values, shifts)]

        def add(a, gain):
            lam = gain*d//D
            gamma = a % D+1
            new = []
            for i, (x, t) in enumerate(zip(tested(), shifts)):
                if x <= a:
                    f = a-x
                    y = D*lam+2*gamma-2-F(f)+D*(a//D)+t
                    weights[i] += gain
                else:
                    y = F(x-a-1)+2*gamma+D*(a//D)+t
                assert y >= 0
                if lam < 6000 and stats["full carries"] < 40:
                    B = gamma*b**lam
                    assert y == B-1-a+x+digits(B-1-a+x, b)+gamma-B+D*(a//D)+t
                    stats["full carries"] += 1
                assert abs(y-x-gain*d*int(x <= a)) <= 100*b
                new.append(y)
            values[:] = new

        while len(set(weights)) < n:
            m = len(set(weights))
            i = next(i for i in range(n) if weights.count(weights[i]) >= 2)
            j = next(j for j in range(i+1, n) if weights[i] == weights[j])
            x = tested()
            if x[i] == x[j]:
                values[:] = x
                x = tested()
                assert x[i] != x[j]
                stats["resolved ties"] += 1
            add(min(x[i], x[j]), max(weights)+1)
            assert len(set(weights)) > m
            assert max(weights) < 2**n
        E = 4*(2**n+max(targets)+10)
        for i in sorted(range(n), key=weights.__getitem__):
            x = tested()
            assert x[i] == min(x)
            add(x[i], E-targets[i]-weights[i])
        assert weights == [E-k for k in targets]
        for y, t, k in zip(values, shifts, targets):
            assert abs(y-D*(E*d//D)+k*(d-t)) < d//2
            stats["target corrections"] += 1


def prefixes(b, stats):
    D = b-1
    for e in range(5):
        for q in range(2, 10):
            V = (b**q-1)//D
            d0 = q+e
            l0 = 23
            last = 0
            for j in range(12):
                w = (V+1)*b**j-1
                assert digits(w, b)+e == d0+D*j and w % b
                Y = w*b**(l0-j)
                assert Y == (V+1)*b**l0-b**(l0-j)
                if j:
                    assert Y-last == D*b**(l0-j)
                last = Y
                if j <= b-2:
                    assert digits(V+j, b)+e == d0+j
                stats["boundary prefixes"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(167)
    stats = Counter()
    for radix in [4, 5, 11, 16, 22, 41]:
        moves(radix, rng, stats)
        prefixes(radix, stats)
    print(dict(stats))
