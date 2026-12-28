"""Finite checks of the identities and numerical comparisons in NestedRows."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from random import Random

from verify_successive_rows import s


def sample(b, rng, tally):
    D = b-1
    h, k, n, w = 150, 15, 5, 3
    a = rng.randint(-5*D, 5*D)
    B = [b**(h-i*k+4*k-i*w) for i in range(n+1)]
    M = [b**(h-i*k) for i in range(n+1)]
    T, S = 0, 0
    for i in range(1, n+1):
        p = 1+i
        U = sum(b**j for j in rng.sample(range(k+w), p))
        Ti = T+U*B[i]
        assert Ti+B[i] <= T+B[i-1]
        assert T%B[i-1] == Ti%B[i] == 0
        assert B[i] >= M[i-1]*b**(2*k)
        assert s(Ti, b) == S+p
        u = rng.randrange(B[i-1])
        assert s(T+u, b) == S+s(u, b)
        tally["nested origin"] += 1
        j = rng.randrange(1, b**(i*k)+1)
        r = rng.randrange(M[i])
        v = j*M[i]-1-r
        v1 = v+s(v, b)+a-s(T+u, b)
        m = h-i*k
        coef = D*(k+4*k-(i-1)*w)+S-s(j-1, b)-a
        assert j*M[i]-1-v1 == r+s(r, b)+coef-s(B[i-1]-1-u, b)
        tally["local retreat"] += 1
        V = M[i]*b**rng.randrange(k)
        j = rng.randrange(M[0]//V)
        z = rng.randrange(V)
        t = rng.randrange(V)
        assert s(j*V+z, b)+a-s(Ti+t, b) == s(z, b)+a+s(j, b)-S-p-s(t, b)
        tally["translated update"] += 1
        T, S = Ti, S+p


def approaches(b, rng, tally):
    for _ in range(300):
        m = 4
        M = b**8
        grid = b**m
        S = rng.randrange(1, (b-1)*m)
        j = rng.randrange(1, grid)
        val = j*M+rng.randrange(-M//2, M)
        idx = val//M
        assert s(idx, b) >= s(j, b)-1
        if s(j, b) <= S+b:
            continue
        V = M
        while s(val//(b*V), b) >= S:
            V *= b
        head = val//V
        assert S <= s(head, b) <= S+b-2
        Y = (head+1)*V
        assert s(Y, b) <= S+b-1
        assert Y >= (j+1)*M
        tally["strict advancement"] += 1
    # The contact convention includes a point just below the grid.
    parent, delta, M = b**21, b**2, b**7
    for _ in range(200):
        v = parent+rng.randrange(-delta, b*M-delta)
        j = max(parent, (v+delta)//M*M)
        assert parent <= j < parent+b*M and j-delta <= v < j+M-delta
        v2 = j-rng.randrange(delta, 10*delta)
        j2 = max(j, (v2+delta)//M*M)
        assert j2 == j and v2 >= j-10*delta
        tally["near miss"] += 1


def budgets(tally):
    for n in (2, 3, 10, 40):
        for p in (3, 10, 50, 100):
            k = 10*n*p+3
            w = k//n
            prev = p//2
            C0 = 3
            S = p+prev
            assert S+C0+p <= w/2 and w >= k/(2*n)
            ratio = Q(1+comb(k+S+C0, S+C0), comb(k+w, p))
            tail = Q(k+S+C0, k+w-p)
            assert ratio <= 2*(2*k)**(prev+C0)*tail**p
            assert tail <= 1-Q(1, 8*n)
            tally["loss fraction"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(249)
    tally = Counter()
    for radix in range(2, 29):
        for _ in range(20):
            sample(radix, rng, tally)
        approaches(radix, rng, tally)
    budgets(tally)
    print(dict(tally))
