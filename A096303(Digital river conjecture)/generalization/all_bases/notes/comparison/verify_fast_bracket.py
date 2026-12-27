"""The finite test and the transfer arithmetic of FastBracket and FastTracking.

The large-base witness order is not run here. At small orders we compare
the ordered update against all lower outputs. At larger orders we check
identities and size inequalities, not convergence of the speed.
"""
from collections import Counter
from fractions import Fraction as Fr
from math import floor
from random import Random

from verify_weighted_boost import digits as s, signed


def trial(b, n, a, H, gamma, p, brute):
    D = b-1
    S = b**n
    bound = b*S-gamma
    reachable = set()
    for i in range(S+1):
        minimal = (p+i+1-a) % D
        reachable.update(range(minimal, H+1, D))
        last = max(reachable)
        if last >= bound:
            return i
        if i == S:
            break
        p = 2*p % D
        lo = (p+i+2-a) % D
        cost = s(i, b)
        if brute:
            nxt = set()
            for x in reachable:
                cap = x+s(x, b)+a-cost
                assert (cap-lo) % D == 0
                nxt.update(range(lo, cap+1, D))
            reachable = nxt
            if reachable:
                assert reachable == set(range(lo, max(reachable)+1, D))
        else:
            start = max(-1, last-D*(n+1)-1)
            cap = max(x+s(x, b) for x in range(last, start, -D))+a-cost
            reachable = {cap} if cap >= 0 else set()
    return None


def ordered(b, rng, data):
    D = b-1
    step = D & -D
    if step == D:
        return
    for _ in range(40):
        n = rng.choice([1, 2])
        p = step*rng.randrange(1, D//step)
        a = rng.randint(-b//8, b)
        H = rng.randint(D, 4*b)
        gap = rng.randint(0, b)
        x = trial(b, n, a, H, gap, p, True)
        assert x == trial(b, n, a, H, gap, p, False)
        data["ordered speed tests"] += 1
        if x is not None:
            q = next(t for t in range(0, D, step) if 2*t % D == p)
            y = trial(b, n, a+1, H, gap+4*b, q, False)
            assert y is not None and y <= x+1
            data["one clock shift"] += 1


def equations(b, rng, data):
    D = b-1
    for _ in range(220):
        n = rng.randint(6, min(35, b//3))
        p = rng.randint(4, n-1)
        B = b**n
        S = B//b
        Z = b**p
        W = Z+b*b
        q = n+rng.randrange(25)
        k = rng.randrange(1, b)
        Y = k*b**q
        C = Y//b
        a = rng.randrange(-b//10, b)
        v = rng.randrange(b**q)
        r = rng.randrange(b**(q-1))
        z = Y-1-v
        out = z+s(z, b)+a-s(C-1-r, b)
        assert Y-1-out == v+s(v, b)-D-a-s(r, b)
        i = rng.randrange(S)
        out = z+s(z, b)+a-s(C+i, b)
        assert Y-1-out == v+s(v, b)+1-D*q-a+s(i, b)
        data["waiting and deficit"] += 1

        l = rng.randrange(1, b)
        j = rng.randrange(0, l)
        i = j*S+rng.randrange(S)
        x = rng.randrange((j+1)*B)
        assert s(Y+x, b)-s(C+i, b) >= s(x, b)-s(i, b)
        assert s((b-l)*B+x, b)-s((b-l)*S+i, b) == s(x, b)-s(i, b)
        assert ((b-l)*(B-S)) % D == 0
        data["unequal prefix widths"] += 1
        for a0 in (1, 2):
            w = rng.randrange((a0-1)*Z+1, a0*Z+1)
            u = a0*Z-w
            assert signed(-w, q, b) == s(u, b)+D*(q-p)-a0
            data["short recovery charts"] += 1
        for w in (W, W-D, Z+1, Z-D+1, 2, rng.randrange(W)):
            w -= (w-2) % D
            if 0 <= w <= W:
                assert w+s(w, b) <= W+2
                data["tracking differences"] += 1
        w = rng.randrange(1, W)
        y = rng.randrange(w)
        assert s(y, b) <= signed(y-w, n, b)+s(w, b)
        data["negative side"] += 1


def large_margins(data):
    D0 = 10**8
    for b in [10**13, 10**16, 10**20, 10**22+1]:
        eta = Fr(1, 2000*(D0+50))
        k = b//10
        size = floor(2*eta*b)
        for i in (1, size//2, size):
            n = k+(D0+40)*i
            p = n-D0
            assert 2*D0+100 < k < n <= 2*k
            assert eta+Fr(2*i, b) < Fr(1, 20)
            assert (b-1)*(n+2)+2*b < b**4
            assert (b-1)*p < b*b
            assert (b-1)*(n-p)-2-b//100 >= 12000000*b
            assert n-D0-11-4 >= n-(D0+40)
            assert 3*b**4 < b**10
            data["large order margins"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(137)
    stats = Counter()
    for base in range(4, 15):
        ordered(base, gen, stats)
    for base in (27, 34, 43, 70, 107, 224, 360, 1024):
        equations(base, gen, stats)
    large_margins(stats)
    print(dict(stats))
