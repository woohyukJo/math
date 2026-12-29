"""Exact checks of the harmonic and digit identities in CrossingPotential."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import factorial
from random import Random


def partial(x):
    # Lower sum for exp(x) at nonnegative x.
    return sum(x**k/factorial(k) for k in range(24))


def log_bounds(x):
    assert x >= 1
    t = 0
    while x >= 2:
        t += 1
        x /= 2

    def series(a):
        u = (a-1)/(a+1)
        s = 2*sum(u**(2*k+1)/(2*k+1) for k in range(18))
        return s, s+2*u**37/37/(1-u*u)

    a, b = series(Q(2))
    c, d = series(x)
    return t*a+c, t*b+d


def check_knots(ts):
    # Phi at all knots, and the discrete integration by parts.
    q = len(ts)-1
    assert ts[0] == 0
    phi = [Q(0)]*(q+1)
    for i in range(q-1, -1, -1):
        assert ts[i] <= ts[i+1]
        phi[i] = phi[i+1]+Q(ts[i+1]-ts[i], max(1, i))
    penalty = max([Q(1, 100)]+[phi[i]-ts[i]+ts[i-1] for i in range(1, q+1)])
    z = phi[0]/2-penalty/2
    vals = [p-penalty for p in phi]
    assert ts[1]+vals[1] == 2*z and vals[1] <= z
    total = 2*z
    harmonic = Q(0)
    for j in range(1, q):
        if j > 1:
            assert (j-1)*(vals[j-1]-vals[j]) == ts[j]-ts[j-1]
            total += vals[j]
        assert j*vals[j] <= z
        harmonic += Q(1, j)
        assert ts[j]+j*vals[j] == total <= (1+harmonic)*z
        exact = sum(Q(j*ts[i], i*(i-1)) for i in range(j+1, q))
        exact += Q(j*ts[q], q-1)
        assert exact == ts[j]+j*phi[j]


def lower_integral(q, j):
    mu = Q(57, 100)
    offset = mu-Q(1, 50*q)
    def f(i):
        return log_bounds(Q(i))[0]+offset-Q(i-1, q)

    grid = sum(Q(j, i*(i-1))*f(i) for i in range(j+1, q))
    grid += Q(j, q-1)*f(q)
    end = log_bounds(Q(j))[1]+offset-Q(j-1, q)
    end += 1-Q(j, q)*(1+log_bounds(Q(q, j))[0])
    assert grid >= end


def digits():
    # On a single unchanged first digit, both digit identities used in (3).
    rng = Random(300)
    for b in (5, 11, 129, 256):
        def s(n):
            d = 0
            while n:
                n, x = divmod(n, b)
                d += x
            return d
        P = b**5
        for _ in range(200):
            u, z = rng.randrange(b), rng.randrange(b)
            i = rng.randrange(b-1)
            clock = (b*u+z)*P//(b*b)
            level = i*P//b
            t = rng.randrange(P//b-clock%(P//b))
            x = rng.randrange(P//b)
            assert s(clock+t) == u+z+s(t)
            assert s(level+x) == i+s(x)
            assert (level-clock+u+z-i) % (b-1) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert partial(Q(4)) > 51
    for n in range(2, 9):
        for seq in combinations_with_replacement(range(5), n):
            check_knots((0, *seq))
    for q, j in ((160, 7), (512, 14), (1000, 22)):
        lower_integral(q, j)
    digits()
    print("CrossingPotential: repeated knots, harmonic bounds and aligned digits passed")
