"""Exact small inequalities and finite combinatorics for HalfCell."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd


def exp_interval(x):
    assert 0 <= x <= 1
    term, acc = F(1), F(1)
    for i in range(1, 10):
        term *= x/i
        acc += term
    return acc, acc+2*term*x/10


def rotations():
    a, z = F("2.718"), F("2.719")
    low, high = exp_interval(F(1))
    assert a < low < high < z
    p1 = 1/(z-1)-F(1, 2)
    assert F("1.5")+p1 > exp_interval(F("0.458"))[1]
    left = F("0.024")
    assert (1-(a-1)*(left+F(1, 2)))*(1+z) < F("0.38")
    area = 0
    for n, value in enumerate(("0.029", "0.062", "0.074", "0.079"), 3):
        t = F(value)
        step = 1-(z-1)*(t+F(1, 2))
        assert step*sum(a**i for i in range(n)) > 1
        area += (t-left)/(n-1)
        left = t
    w = F("0.524")
    x = exp_interval(w)[1]-1-w
    assert x < F("0.165")
    for cap in ("0.351", "0.86"):
        x = max(x, z*x+(z-1)*w-1)
        assert x < F(cap)
    negative = (F("1.024")-F("0.958"))/4
    assert area == F("0.0175") > negative == F("0.0165")
    assert F("0.024")-negative == F("0.0075")
    assert F("0.5")/F("0.503") < F(199, 200)
    print("positive area >=", area, "negative area <=", negative)


def cyclic(n, counts):
    for size in range(1, 1 << n):
        indices = [i for i in range(n) if size >> i & 1]
        gaps = [j-i for i, j in zip(indices, indices[1:]+[indices[0]+n])]
        for length in range(1, n+2):
            if max(gaps) > length:
                continue
            if len(indices) > 1:
                if any(x+y <= length for x, y in zip(gaps, gaps[1:]+gaps[:1])):
                    continue
                assert len(indices)*length < 2*n
            assert all(any((i-j) % n < length for i in indices) for j in range(n))
            counts["minimal circular covers"] += 1


def charges(n, counts):
    # Check the loss locally for every terminating component together.
    for f in product(range(-1, n), repeat=n):
        current = set(range(n))
        chains = {}
        for i in current:
            seen = set()
            while i >= 0 and i not in seen:
                seen.add(i)
                prev, i = i, f[i]
            if i < 0:
                chains[prev] = max(chains.get(prev, 0), len(seen))
        for k in range(1, n+1):
            current = {f[i] for i in current} - {-1}
            assert n-len(current) >= sum(min(k, l) for l in chains.values())
            counts["partial map losses"] += 1


def sizes(counts):
    for b in range(4, 600):
        m = b-1
        while m % 2 == 0:
            m //= 2
        seen = {0}
        for x in range(1, m):
            if x in seen:
                continue
            y, ell = x, 0
            while y not in seen:
                seen.add(y)
                y = 2*y % m
                ell += 1
            u = ell
            while gcd(u, b) > 1:
                u //= gcd(u, b)
            assert 2*u < b
            counts["orbit sizes"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    rotations()
    for n in range(1, 13):
        cyclic(n, tally)
    for n in range(1, 6):
        charges(n, tally)
    sizes(tally)
    print(dict(tally))
