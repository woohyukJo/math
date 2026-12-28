"""Rational and finite identities for the moving average in FoldedWeights."""
from fractions import Fraction as Q
from math import gcd
from random import Random

B = 2**64
L = Q(1, 2**16)
S = Q(1, 2**15)


def upper(b=B):
    # Remainder after the translated floor and the time kernel.
    # Use b**(1/40)<=30.32/10 at the first endpoint only.
    c = Q("30.32")
    root = 2**32
    loss = 4*root/(L*b-1)
    return S+12*L+2*(loss+c*20000/root)


def estimates():
    c = Q("30.32")
    assert (c/10)**40 > B
    assert 4*Q(1, 2**15) < 1
    assert (1+15*Q(".694")+Q(1, 3))/3 < 4
    assert upper() < Q(".00063")
    N = 5*2**34
    error = (24*N+110)/Q(B)+L/3+12*L**2
    assert upper()+(32*N+12)/Q(B)+4*error < Q(".00066")
    assert error < Q(1, 64000)
    log = 64*Q(".694")
    C = c*(2+log)/3/2**32
    assert 3*2**20*(C+Q(1, B)) < Q(11, 32)
    assert 2**21*(C+Q(1, B)) < Q(".235")
    assert 2**18*(C+Q(1, B)) < Q(".03")
    assert 50000*(C+Q(1, B)) < Q(".006")
    err = Q(".006")
    assert (Q("1.57")+err)/(Q(".57")+err) > (1-Q(1,4096))**(-4096)
    assert (Q("1.57")+err)/(1+err) > (1-Q(".44")/4096)**(-4096)
    discrepancy = 2*(2+log)*C/3
    assert 2049*discrepancy+Q(6,2048) < Q(".011")
    assert Q(".011")+Q(2,2048) < Q(".012")
    assert Q(6, 2**21)+Q(2, 2**21) < Q(1, 2**17)


def exact_tests():
    rng = Random(894)
    for _ in range(4000):
        d = rng.randint(1, 100)
        w = Q(rng.randint(1, 200), 401)
        mass = sum(max(0, 1-min(Q(j,d), 1-Q(j,d))/w)
                   for j in range(d))/d
        x = d*w % 1
        assert mass-w == x*(1-x)/(d*d*w)
        assert 0 <= mass-w <= Q(1,d)
        n = rng.randint(1, 75)
        h = rng.randint(1, 500)
        v = h % n
        zeroes = sum(h-abs(j*n) for j in range(-h//n, h//n+1)
                     if abs(j*n) < h)
        assert n*zeroes-h*h == v*(n-v) <= n*h
        y = rng.randint(0, d)
        assert 1 <= d//gcd(y, d) <= d


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    estimates()
    exact_tests()
    print("4000 tent and time-kernel identities; endpoint bounds passed")
