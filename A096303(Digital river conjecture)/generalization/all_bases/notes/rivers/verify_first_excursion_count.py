"""Arithmetic checks for FirstExcursionCount. No asymptotic tests."""
from collections import Counter
from math import comb
from random import Random


def s(x, b):
    assert x >= 0
    total = 0
    while x:
        x, digit = divmod(x, b)
        total += digit
    return total


def signed_trial(b, h, coefficient, rng, counts):
    D = b - 1
    P = b**h
    d = P-D*h-coefficient
    row = rng.randrange(b*P)
    v = rng.choice((P-1, rng.randrange(P), 0, -1, -rng.randint(1, h)))
    for _ in range(12):
        X = (row+1)*P-1-v
        assert -P <= v < P and X >= 0
        assert (X+d+v-row+coefficient-1) % D == 0
        if v >= 0:
            v1 = v+s(v, b)+coefficient-s(row, b)
            hold = int(v1 >= P)
            v1 -= hold*P
            counts["hold" if hold else "nonnegative"] += 1
        else:
            y = -1-v
            v1 = -1-(y+s(y, b)+s(row+1, b)-D*h-coefficient)
            hold = 0
            counts["negative"] += 1
        assert X+s(X, b)+d == (row+2-hold)*P-1-v1
        assert (v1-row-1+hold+coefficient-1-2*(v-row+coefficient-1)) % D == 0
        v, row = v1, row+1-hold


def prefix_count(b, n, f, r, counts):
    # A prefix with a unit in the leading f out of n places.
    reached = [0]*(r+1)
    for j in range(b**(n-f), b**n):
        v = s(j, b)
        if v <= r:
            reached[v] += 1
            assert s(j+1, b) <= v+1
    assert reached[0] == 0
    for v in range(1, r+1):
        assert reached[v] <= f*comb(n+v-2, v-1)
        if v < b:
            assert reached[v] == comb(n+v-1, v)-comb(n-f+v-1, v)
        counts["prefix bounds"] += 1


def interval(b, h, rng, counts):
    D = b-1
    R = h**8
    M, m = 1, 0
    while M < (h+2)**32:
        M *= b
        m += 1
    q, Q = 0, 1
    while Q < h**4:
        q, Q = q+1, Q*b
    assert M < b**h and 3*Q < 2*R and h*h <= Q
    a = (b+2)//3
    for _ in range(60):
        j = rng.randrange(b**min(36, h+1-m))
        u = rng.randint(1, 2*R)
        t = (j+1)*M-u
        assert s(t, b) == s(j, b)+D*m-s(u-1, b)
        v = rng.randrange(R)
        assert s(t, b) > s(v, b)+a
        assert v+s(v, b)+a-s(t, b) == v+s(v, b)+a-s(j, b)-s(M-u, b)
        assert (v-t+a-1-(v-(M-u)+a-s(j, b)-1)) % D == 0
        counts["late costs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(260), Counter()
    for b in range(4, 60):
        for _ in range(100):
            signed_trial(b, rng.randint(8, 15), rng.randint(-b, b), rng, counts)
        for h in (300, 490, 1200):
            interval(b, h, rng, counts)
    for b in range(3, 13):
        for n in range(3, 6):
            for f in (1, n-1, n):
                prefix_count(b, n, f, 6, counts)
    print(dict(counts))
