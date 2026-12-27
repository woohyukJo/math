"""Finite prefix conventions and harmonic comparisons, without sampling the cutoff."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_harmonic_passage import H, phi


def digits(b, x):
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def cell(b, n, stats):
    S = b**n
    V, W = S//b, S//(b*b)
    # Small test floors exercise the bookkeeping. No claim of a
    # subcritical bound is needed in this finite check.
    a = b-1
    paths = [0, 2, b, b+5]
    for x0 in paths:
        x, t = x0, 0
        xlist = [x]
        while t < S and x < S:
            x += digits(b, x)+a-digits(b, t)
            t += 1
            xlist.append(x)
        for j in range(1, b-1):
            indices = [next(((i-1)//W for i, v in enumerate(xlist[1:], 1)
                             if v > level*V+1+(i-1)//W), None) for level in (j, j+1)]
            c, e = indices
            if e is None:
                continue
            assert c is not None and c <= e
            assert xlist[c*W] <= j*V+c
            stats["first cells"] += 1
            u, z = divmod(c, b)
            if e//b != u:
                continue
            target = next(i for i in range(c*W, len(xlist)) if xlist[i] >= (j+1)*V)
            assert (target-c*W-1)//W <= e-c
            start = target
            while start > c*W and xlist[start-1] >= j*V:
                start -= 1
            for i in range(start, target):
                assert digits(b, i) == u+z+digits(b, i-c*W)
                y = xlist[i]-j*V
                assert xlist[i+1]-j*V == y+digits(b, y)+a+j-u-z-digits(b, i-c*W)
                stats["prefix steps"] += 1


def group(rng, stats):
    for _ in range(1200):
        C = F(rng.randrange(40, 100))
        D = F(rng.randrange(4000), 20)
        if D/C > H[35]:
            continue
        j = bisect_right(H, D/C)-1
        d = D-rng.randrange(int(D)+1)
        steps = 0
        while d >= C:
            d = d-C*phi(d/C)
            steps += 1
            assert d >= 0
        assert steps <= j
        assert C*(phi(D/C)-phi((D+steps)/C)) <= 1
        stats["groups"] += 1
    for b in range(10, 211):
        assert len({(a, m) for a in range(b-1) for m in range(1, b+1)}) <= b*b
        # Compare the exponents at h=b**(b**6) using only small integers.
        assert 2*(b*b)*(b*b+5)+b*b < b**6
        assert 3*(b*b+21*b**6) < 2**(b*b)
        stats["height comparisons"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    count = Counter()
    for base, order in [(7, 4), (17, 3), (23, 3), (41, 3), (53, 3)]:
        cell(base, order, count)
    group(Random(157), count)
    assert count["prefix steps"] > 0
    print(dict(count))
