"""Rational identities for FastMoment. The base and the cycle are never scanned."""
from fractions import Fraction as Q
from random import Random


def frac(x):
    return x % 1


def signed_distance(x):
    return min(frac(x), 1-frac(x))


def triple(x, high, rng):
    xs = [x/4, x/2, x]
    expected = (3-2*x, 1-x, x)
    if high:
        xs = [1-z for z in xs]
        expected = (x/2, 1-x/2, 3-Q(5, 2)*x)
    cost = signed_distance(xs[0])+signed_distance(xs[1])

    def charge(zs):
        u = [frac(z-y) for z, y in zip(zs, xs)]
        return u[0]+2*u[1]+u[2]-cost

    for z, v in zip(xs, expected):
        assert charge([z]*3) == v >= Q(1, 8)
    zs = [Q(rng.randint(-500, 500), 251) for _ in range(3)]
    variation = sum(abs(a-b) for a, b in zip(zs, zs[1:]))
    assert charge(zs) >= Q(1, 8)-4*variation


def variation(n):
    vals = [min(k, n-k) for k in range(n)]
    assert sum(abs(vals[(k+1) % n]-2*vals[k]+vals[k-1])
               for k in range(n)) <= 4


def scalar():
    # The quadratic in K has positive derivative for K >= 6.
    assert 4*6**2-15*6-27 > 0 and 8*6-15 > 0
    assert Q(2, 16**2)/(1+Q(2, 16)) == Q(1, 144) > Q(1, 24*7)
    assert Q(11, 16)*Q(4, 11) > Q(1, 5)
    assert -Q(3, 4)+Q(11, 8)*(Q(1, 6)+Q(32, 100)) < Q(1, 6)-Q(1, 5)
    # At b=128 use log(12)<5/2, then differentiate.
    assert Q(128, 16)+7+Q(5, 2) < Q(128, 7)
    assert Q(1, 16)+Q(1, 128+64) < Q(1, 7)
    assert Q(1, 7)+Q(4, 128*7)+Q(4, 128**2) < Q(15, 100)
    assert (1+Q(6, 128))/Q(85, 100) < Q(5, 4)
    assert Q(10*128, 6*127) < 2
    # For b>=128 use log b >= 4, sqrt b >= 11 and log(b/16+4)<=log b.
    assert Q(2, 44)+Q(5, 4)*(Q(3, 4)*Q(5, 4)+Q(7, 44)+Q(1, 11)) < 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(775)
    for i in range(1001):
        for bit in (False, True):
            triple(Q(1, 4)+Q(i, 4000), bit, rng)
    for n in range(3, 1000, 2):
        variation(n)
    scalar()
    print("2002 triples, 499 variation sums and common scalar bounds")
