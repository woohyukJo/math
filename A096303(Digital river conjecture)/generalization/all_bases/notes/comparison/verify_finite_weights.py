"""Local checks for FiniteWeights and PowerTrials. No unbounded search."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from random import Random
from collections import Counter

from verify_third_passage import digit_sum as s


def nested_values(rng, tally):
    # Nested time intervals with integer heights. Each endpoint map is
    # nondecreasing, bounded and at least its argument.
    for b in (2, 3):
        for _ in range(50):
            N = b*b
            M = 6
            constraints = {}
            for l in (1, b, N):
                for t in range(0, N, l):
                    cutoff = rng.randrange(M)
                    hi = rng.randint(cutoff, M)
                    rate = rng.randrange(1, 5)
                    bump = rng.randrange(l+1)
                    table = [min(M, rate*x+bump, hi if x < cutoff else M)
                             for x in range(M+1)]
                    assert all(v >= x for x, v in enumerate(table))
                    assert sorted(table) == table
                    constraints[t, l] = table

            def upper(t, l, x):
                cap = constraints[t, l][x]
                if l == 1:
                    return cap
                z = x
                for j in range(b):
                    z = upper(t+j*(l//b), l//b, z)
                return min(cap, z)

            start = rng.randrange(4)
            seen = set()
            for tail in combinations_with_replacement(range(start, M+1), N):
                path = (start,)+tail
                if all(path[t+l] <= table[path[t]]
                       for (t, l), table in constraints.items()):
                    seen.add(path[-1])
            assert seen == set(range(start, upper(0, N, start)+1))
            tally["clipped grids"] += 1


def prefixes(b, rng, tally):
    D = b-1
    for _ in range(100):
        n = rng.randrange(4, 30)
        w = rng.randrange(1, n)
        i, j = rng.randrange(b**6), rng.randrange(b**6)
        k = rng.randrange(b**n)
        y = rng.randrange(b**(n-w))
        assert s(i*b**n+k, b) == s(i, b)+s(k, b)
        assert s(j*b**(n-w)+y, b) == s(j, b)+s(y, b)
        a = rng.randint(-b, 2*b)
        c = a+s(j, b)-s(i, b)
        assert c+s(y, b)-s(k, b) == (
            a+s(j*b**(n-w)+y, b)-s(i*b**n+k, b))
        tally["inherited test"] += 1
        v = rng.randrange(1, 7)
        U = b**v
        low = 1-(D+1)//2-3
        high = (b+1)//2+8 if v == 1 else U-(v-2)*D-(b+1)//2
        assert low >= high-2*U
        for u in range(v+1, v+6):
            assert b**u-u*D >= high+(u-v)*3*U
        assert high-U+v*D == ((b+1)//2+7 if v == 1 else 2*D-(b+1)//2)
        tally["support"] += 1


def repeats(b, rng, tally):
    D = b-1
    period = rng.randrange(1, b-1)
    j = 1
    for l in range(1, 15):
        distance = period*b**l
        assert distance % period == 0
        assert j+distance < b**(l+1)
        for _ in range(25):
            i = rng.randint(j+1, j+distance)
            k = 0
            while i % b**(k+1) == 0:
                k += 1
            assert k <= l
            u = i+rng.randrange(500)*distance
            assert u % b**k == 0
            v = rng.randrange(1, 5)
            S = b**8
            B = S*b**v
            z = rng.randrange(1, B+1)
            assert (s(u*B-z, b)-s(u*S, b)
                    >= s(i*B-z, b)-s(i*S, b))
            assert distance*(B-S) % D == 0
            tally["negative inputs"] += 1
        j += distance


def slack(b, tally):
    D = b-1
    for n in (256, 1024, 2048):
        for v in range(1, 4):
            S, U = b**n, b**v
            L = S*U
            eta, theta, delta0 = F(1, 20*b), F(1, 10*b), F(1, 3*b)
            I = D*(n+v+2)+U+3
            assert 3*b*I <= min(n**12, theta*L, (1-eta)*L)
            assert I**2 <= delta0*U*n**5
            assert eta*L > 1+(n+1)**5
            assert (n+1)**12 <= theta*L
            assert (b-eta)*L < b*L-1-(n+1)**5
            tally["slack"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(287), Counter()
    nested_values(rng, counts)
    for base in range(11, 75):
        prefixes(base, rng, counts)
        repeats(base, rng, counts)
        slack(base, counts)
    print(dict(counts))
