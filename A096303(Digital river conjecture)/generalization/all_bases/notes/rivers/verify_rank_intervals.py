"""Finite calculations for RankIntervals. No infinite minima are assumed."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random

from verify_single_drift import digits


def ratios(ell, rng, stats):
    leads = [rng.randrange(1,ell**3+1) for _ in range(ell)]
    for size in range(2,ell+1):
        shortest = max(leads)+1
        largest = Q(0)
        for chosen in combinations(range(ell),size):
            available = {Q(0), Q(1)}
            for i,j in combinations(chosen,2):
                a,z = (i,j) if leads[i] <= leads[j] else (j,i)
                gap = leads[z]-leads[a]
                for k in range((z-a) % ell,gap,ell):
                    assert (a+k-z) % ell == 0
                    available.add(Q(k,gap))
            avail = sorted(available)
            missed = max(y-x for x,y in zip(avail,avail[1:]))
            diameter = max(leads[i] for i in chosen)-min(leads[i] for i in chosen)
            assert missed*diameter <= ell
            shortest = min(shortest,diameter)
            largest = max(largest,missed)
            stats["subset gaps"] += 1
        assert shortest*largest <= ell


def exits(b, stats):
    D = b-1
    m = D // (D & -D)
    ds = [digits(b,x) for x in range(b**6)]

    def first(x, a, k):
        while x < b**k:
            x += ds[x]+a
        return x-b**k

    def label(x):
        return min(x*pow(2,i,m) % m for i in range(m))

    for k0 in (2,3):
        for k in range(k0+1,min(k0+3,6)):
            for drift in range(1,6):
                a0 = drift+D*(k-k0)
                J = a0+D*k0
                if J+D >= b**k0:
                    continue
                for lab in set(label(r) for r in range(m)):
                    fixed = {first(x,a0,k0) for x in range(J) if label(x+a0) == lab}
                    starts = [x for x in range(J+D) if label(x+drift) == lab]
                    inner = {first(x,drift,k) for x in starts}
                    assert inner <= fixed
                    current = {first(y,drift+1,k) for y in fixed}
                    final = {first(x,drift,k+1) for x in starts}
                    assert len(final) <= len(current) <= len(fixed)
                    stats["common images"] += 1
                    if len(current) < len(fixed):
                        stats["strict reductions"] += 1


def scales(stats):
    for b in range(3,23):
        def beta(v):
            return 2*v/((b-1)*(1-v))
        for m in range(2,21):
            a,v,c = (Q(t,3*m) for t in (m-1,m,m+1))
            middle = (beta(a)+beta(v))/2
            rate = middle*(1/v-1)*(b-1)/2
            assert rate == middle/beta(v)
            assert beta(c)*rate > middle and rate < 1
            stats["drift scales"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    rand = Random(51)
    for period in range(2,9):
        ratios(period,rand,counts)
    for base in range(3,8):
        exits(base,counts)
    scales(counts)
    print(dict(counts))
