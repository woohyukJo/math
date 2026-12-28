"""Rational margins and arithmetic checks for WideFast."""
from collections import Counter
from random import Random
from fractions import Fraction as F


def exp_bounds(x):
    term = total = F(1)
    for j in range(1, 37):
        term *= x/j
        total += term
    assert 0 <= x <= 5
    return total, total+term/4


def real_checks():
    b = 128
    l, h = exp_bounds(F(47, 10))
    assert b*(1-1/l)/F(47, 10) > exp_bounds(F(47*68, 1000))[1]
    assert (F(1, 8)-F(1, b))*F(959, 1000) > F(111, 1000)
    assert (1/exp_bounds(F(47, 10)*(F(111, 1000)-F(2, b)))[0]
            < 1-1/exp_bounds(F(47, 10)*(F(24, 100)-F(1, b)))[0])
    assert F(1042, 1000)*(F(92, 100)+F(4, b)) < 1
    r = F(959, 1000)
    assert r*(1+(F(1, 20)-F(1, b*b))*r*r) > 1
    for p, bound in [(2, 1), (4, 2), (16, 6)]:
        w = F(127, 4)+4
        assert (p+1)*w < 127*bound
        assert bound*(w/p+1) < F(127, 6)


def orbit_checks(b, stats):
    D = b-1
    d0 = D & -D
    factor = pow(2, b**b.bit_length(), D)
    # b^ceil(log2 b) is divisible by the part of each period supported on b.
    seen = set()
    for start in range(d0, D, d0):
        if start in seen:
            continue
        cycle = []
        d = start
        while d not in seen:
            seen.add(d)
            cycle.append(d)
            d = d*factor % D
        assert start == d
        u = len(cycle)
        assert u*2 <= D
        stats["orbits"] += 1
        if u*6 <= D:
            continue
        for g in range(2, (b+1)//2+9):
            mult = 3
            for d in cycle:
                v = (g-1-d) % D
                count = int(2*v <= D+g-1)+int(v > 0 and 2*v <= g-1)
                if d >= g and 2*d < D+g-1:
                    assert count == 0
                if count == 2:
                    assert 2*d >= g-1 and d < g-1
                mult = min(mult, count+1)
                if mult*2*u <= D:
                    break
            assert mult*2*u <= D
            stats["long orbit tests"] += 1


def graph_checks(b, rng, stats):
    K = (23*b+39)//40-5
    assert 40*(K+4) < 23*b and 2*K > b-1
    for j in range(1, 17*b//25):
        kmax = min(K, (70*b-605)//100-j)
        if kmax >= 1:
            assert 100*(b-j)-205 >= 100*(kmax+4)+30*b
            stats["application widths"] += 1
    for _ in range(8):
        n = rng.randrange(1, 5*K)
        k = rng.randint(1, min(n, K))
        nxt = [rng.randrange(-1, n) for j in range(n)]
        if rng.randrange(2):
            nxt[:k] = list(range(1, k))+[-1]
        current = set(range(n))
        for j in range(k):
            current = {nxt[i] for i in current if nxt[i] >= 0}
        if n-len(current) < k:
            assert all(nxt[i] >= 0 for i in current)
            assert {nxt[i] for i in current} == current
        stats["partial functions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    real_checks()
    tally = Counter()
    for b in range(128, 1550):
        orbit_checks(b, tally)
        k = (23*b+39)//40-5
        assert 2*k > b-1 and 40*(k+4) < 23*b
        for j in (1, 17*b//25-2):
            w = (7*b-10*j-40+9)//10
            assert w >= 1 and 20*(b-j-(w-1))-21 > 60+6*b
    rng = Random(363)
    for b in range(128, 440):
        graph_checks(b, rng, tally)
    print(dict(tally))
