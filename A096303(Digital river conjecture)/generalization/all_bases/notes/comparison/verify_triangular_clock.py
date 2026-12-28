"""Arithmetic of TriangularClock."""
from fractions import Fraction as Q
from random import Random


def sd(x, b, h):
    s = 0
    for _ in range(h):
        x, w = divmod(x, b)
        s += w
    return s+x


def counts(b, rng):
    D = b-1
    for _ in range(400):
        i, x = rng.randint(0, 50*b), rng.randint(-4*b**2, 70*b**2)
        delta = rng.randint(-2*b, 2*b)
        n, d = divmod(x-i-delta, D)
        y = x+sd(x, b, 2)+1-delta-sd(i, b, 1)
        dn = 2*d//D-(i+delta-n+d)//b-x//(b*b)+i//b
        assert y == i+1+delta+(2*d % D)+D*(n+dn)


def weights(L):
    w = {k: L-abs(k) for k in range(1-L, L)}
    assert sum(w.values()) == L*L
    assert 3*sum(abs(k)*v for k, v in w.items()) <= L**3
    assert all(sum(abs(k-a)*v for k, v in w.items()) <= (L-1)*L**2 for a in w)
    assert all(v == sum(0 <= a-k < L for a in range(L)) for k, v in w.items())


def margins():
    b = 2**80
    log_bound = Q(".694")*80
    eps = Q(1, 2**10)
    # C_b/b at the endpoint. Both log factors then decrease against the powers.
    C = 10*(2+log_bound)*4/(3*2**40)
    assert b*eps/160-1 > Q(b, 164000) and eps/160 < Q(1, 2**17)
    assert 12*eps/160+Q(2**17, b)+164000*C+Q(32*2**51+12, b) < eps/4
    assert 24*Q(2**51, b)+Q(110, b)+eps/480 < eps/128
    eps = Q(1, 2**16)
    assert 12*eps/128+Q(32*2**51, b) < eps/8
    assert 24*Q(2**51, b)+Q(110, b)+eps/512 < eps/128
    assert (Q(1, b)+C)*2**23 < Q(".01")
    assert Q(20, 9)*(2+log_bound)**2/2**38 < Q(1, 2**25)
    assert Q(16400, 2**25)+Q(6, 2**14) < Q(1, 1024)
    assert Q(1, 1024)+Q(2, 2**14) < Q(".002")
    assert Q(5*(b//2**23)+4, b-1) < Q(1, 2**20)
    assert Q(b, 2**24)+7+log_bound < Q(b, 2**23)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    margins()
    rng = Random(875)
    for b in (3, 8, 11, 128, 65537):
        counts(b, rng)
    for L in range(1, 101):
        weights(L)
    print("2000 unwrapped counts, 100 triangular weights and scalar margins")
