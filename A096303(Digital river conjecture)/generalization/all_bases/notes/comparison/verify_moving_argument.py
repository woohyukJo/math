"""Identities and one-sided conventions in MovingArgument."""
from cmath import exp
from fractions import Fraction as Q
from math import floor, gcd, pi, sqrt
from random import Random


def e(x):
    return exp(2j*pi*float(x % 1))


def frac(x):
    return x % 1


def cycle(m, a):
    xs = []
    x = a
    while True:
        xs.append(Q(x, m))
        x = (2*x) % m
        if x == a:
            return xs


def complete(xs, m, k):
    n = len(xs)
    data = [e(k*x) for x in xs]
    coefs = [sum(z*e(Q(-v*i, n)) for i, z in enumerate(data))/n
             for v in range(n)]
    assert max(abs(c) for c in coefs)*n <= sqrt(m*gcd(m, k))+1e-9
    return data, coefs


def fourier_tests(m, a, rng):
    xs = cycle(m, a)
    n = len(xs)
    for k in (1, 2, 3, m//2, m):
        data, coefs = complete(xs, m, k)
        # Arbitrary curved test phase. This checks the expansion, not a bound.
        t = [Q(i, 2*n+1) for i in range(2*n+1)]
        z = [x*x/3+x-1 for x in t]
        p, q = rng.randrange(n), n+rng.randrange(1, n+1)
        actual = sum((data[i % n]-coefs[0])*e(k*z[i]) for i in range(p, q))
        rhs = sum(coefs[v]*sum(e(k*z[i]+Q(v*i, n)) for i in range(p, q))
                  for v in range(1, n))
        assert abs(actual-rhs) < 1e-8
    return n


def floor_tests(m, a):
    xs = cycle(m, a)
    n = len(xs)
    rho = Q(1, 35)
    for start in range(n):
        terms = 0
        for i in range(start, start+2*n+1):
            x, xp = xs[i % n], xs[(i+1) % n]
            eps = floor(2*x)
            z = Q((7*i) % 11-8, 7)
            for y in (-rho, -rho/2, Q(0), rho/2, rho):
                centered = x-xp-z-y+frac(z+x+y)
                assert centered == eps-floor(z+y+x)
                assert eps-floor(z+x+rho) <= centered <= eps-floor(z+x-rho)
                terms += 1
    return terms*n


def monotone_derivative():
    # Rational model of the bound on the possible duration at cancellation.
    tests = 0
    for k in range(1, 40):
        for y in range(1, 20):
            p, L, delta = Q(y*y), Q(y, 4), Q(1, 1000)
            assert p-L >= p/2
            assert (2*L/k+2*delta)/(p/(2*k)) == (4*L+4*k*delta)/p
            tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(787)
    cases = [(3, 1), (7, 3), (9, 1), (15, 7), (19, 2), (31, 1), (33, 7), (43, 2)]
    print("periods", [fourier_tests(m, a, rng) for m, a in cases])
    print("centered floor identities", sum(floor_tests(m, a) for m, a in cases))
    print("duration bounds", monotone_derivative())
