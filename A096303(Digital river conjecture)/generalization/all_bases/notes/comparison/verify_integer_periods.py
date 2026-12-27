"""Exact finite checks for the two arrays in IntegerPeriods."""
from bisect import bisect_left
from collections import Counter
from math import isqrt
from random import Random


def staircase(J):
    Y = [0]*(J+1)
    Y[J] = J
    k = [0]*J
    M = [J]*J
    for j in range(J, 0, -1):
        u = Y[j]
        Y[j-1] = u+max(k[u-1], 1)
        for v in range(u, Y[j-1]):
            M.append(j)
            k.append(1+k[v-j])
    return Y, k, M


def constructive(J, stats):
    Y, k, M = staircase(J)
    X = [0]+[x for x in range(J, len(M)) if k[x] > k[x-1]]
    assert all(k[x]-k[x-1] in (0, 1) for x in range(J, len(k)))
    assert X[1] == J
    error = 0
    t = isqrt(J)
    for i in range(1, len(X)):
        x = X[i]
        m = M[x]
        d = x-X[i-1]-m
        assert d in (0, 1) and (not d or M[x] < M[x-1])
        error += d
        assert m*i == J+1+x-Y[m-1]-error
        assert J-2*i <= i*m <= J
        stats["corner identity"] += 1
    assert error <= 2*t+2
    assert k[-1] <= J
    for j in range(1, J):
        w = Y[j-1]-Y[j]
        assert w == k[Y[j]-1]
        assert 0 <= (J+1)-w*(j+1) <= 2*t+j+6
        stats["reverse widths"] += 1
    for d in range(J, len(k)):
        for v in (0, 1) if d > J else (0,):
            N = k[d-v]
            assert 1 <= N <= J and d+N >= Y[M[d]-1]
            if d+N < Y[0]:
                assert M[d+N] <= M[d]-1
            stats["restart"] += 1


def capacities(r, cap):
    W = len(r)
    k = [0]*(W+1)
    for d, step in enumerate(r):
        if d >= step:
            k[d] = 1+k[d-step]
    k[W] = k[W-1]
    assert all(k[i]-k[i-1] in (0, 1) for i in range(1, W+1))
    F = [cap]*W+[0]
    for d in reversed(range(W)):
        if k[d]:
            F[d] = min(cap, 1+F[min(W, d+k[d])])
    assert all(F[i] >= F[i+1] for i in range(W))
    return k, F


def converse(gen, stats):
    for _ in range(1600):
        W = gen.randint(45, 660)
        # Different step sizes and caps. Use the tail where r >= F.
        r = sorted([gen.randint(1, W//4) for _ in range(W)], reverse=True)
        cap = gen.randint(8, 28)
        k, F = capacities(r, cap)
        left = max([d+1 for d in range(W) if F[d] > r[d] or F[d] == cap]+[0])
        keys = [-x for x in F]
        if left == W:
            continue
        a = left
        for j in range(F[left], 0, -1):
            c = bisect_left(keys, 1-j, a)
            assert c-a <= k[a]
            assert j*k[c] <= (j+1)*k[a]+2*j
            if a == c:
                stats["skipped thresholds"] += 1
            stats["tail steps"] += 1
            a = c
        assert a == W


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for n in list(range(2, 600))+[1200, 10007]:
        constructive(n, counts)
    converse(Random(173), counts)
    print(dict(counts))
