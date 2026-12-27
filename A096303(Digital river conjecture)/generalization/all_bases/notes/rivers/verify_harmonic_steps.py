"""Finite arithmetic tests for HarmonicSteps. No asymptotic cutoffs."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_harmonic_holds import H, phi
from verify_repeated_cells import ext
from verify_split_rows import digits as s


def boundary_check(stats):
    for k in range(1, 28):
        for j in range(1, 13):
            lam = F(j, 13)
            X = H[k] + lam/(k+1)
            assert X-phi(X) == H[k-1]+lam/k
            time = X-H[k]
            for i in range(k-1):
                assert X-time == H[k-i] > 1
                time += phi(X-time)
            assert X-time == 1
            assert time+phi(1) == X
            assert X-F(1, 4) > 0
            for z in (F(1, k+1), F(1, k)):
                assert 1+H[k]-k*z in (H[k], H[k+1])
            stats["boundary identities"] += 1


def coordinate_check(b, gen, stats):
    D = b-1
    for _ in range(260):
        n = gen.randint(3, 12)
        B = b**n
        P = b*B
        C = gen.randrange(-b, b)
        j = gen.randrange(b)
        v = gen.randrange(b)
        i = gen.randrange(B)
        y = gen.randrange(P)
        z = y+(j-v)*B
        # The entire segment is unheld up to its last ordinary input.
        inc = s(y, b)+C+j-s(v*B+i, b)
        assert inc == ext(z, B, b)+C-s(i, b)
        assert (z-i+C-1 - (y-v*B-i+C+j-1)) % D == 0
        assert z+inc-B == y+inc+(j-v-1)*B
        stats["smaller clock"] += 1
        J = gen.randrange(1, 3*b)
        r = gen.randrange(1, 2*b)
        neg = -gen.randint(1, B)
        Y = (J+r)*B+neg
        new = Y+ext(Y, B, b)+C-s(i, b)
        d = -1-neg
        assert (J+r)*B-1-new == d+s(d, b)+1-C-J-r-s(B-1-i, b)
        assert (new-(i+1)+C-1-2*(Y-i+C-1)) % D == 0
        stats["negative depth"] += 1


def actual_comparison(b, gen, stats):
    n = 2
    B = b**n
    for _ in range(65):
        C = gen.randrange(-b//6, b//3+1)
        J = gen.randrange(1, b)
        x = gen.randrange(-(b-1)*n, B)
        y = x
        Y = J*B+x
        r = 0
        for t in range(B):
            Y += ext(Y, B, b)+C-s(t, b)
            y += ext(y, B, b)+C+J+r-s(t, b)
            if y >= B:
                r += 1
                y -= B
                stats["ordinary crossings"] += 1
            assert Y == (J+r)*B+y
            stats["ordinary inputs"] += 1
        assert (Y-B)//B == J+r-1+y//B


def branch_check(stats):
    # Enumerate every string of allowable branches via their reachable
    # pairs (large remainder or small physical offset, cumulative shortage).
    for k in range(1, 21):
        B = 10**7
        states = {(False, 0)}
        for _ in range(150):
            nxt = set()
            for ready, total in states:
                for r in (k, k+1):
                    for y in (-1, 0, B//3, B-20):
                        if (r == k or ready) and y < B//2:
                            continue
                        if ready and r == k:
                            continue
                        short = k-((r-1)*B+y)//B
                        assert short in (0, 1)
                        nxt.add((y % B >= B//2, total+short))
                        for early in (False, True):
                            if early and y >= 0:
                                continue
                            offset = -1-y if early else B-1-y
                            actual = B+r-int(early)
                            short = B+k+1-actual
                            assert short in (0, 1)
                            nxt.add((offset <= B//3, total+short))
                            stats["block branches"] += 1
            assert {err for ready, err in nxt} == {0, 1}
            assert all(ready for ready, err in nxt if err)
            states = nxt


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(118)
    data = Counter()
    boundary_check(data)
    for base in (4, 5, 8, 9, 13, 20, 29, 43, 90, 10**8+1):
        coordinate_check(base, rng, data)
        if base <= 43:
            actual_comparison(base, rng, data)
    branch_check(data)
    print(dict(data))
