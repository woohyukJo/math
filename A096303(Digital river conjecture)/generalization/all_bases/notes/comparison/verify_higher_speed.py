"""Prefix and weight checks for UpperBoost and HigherSpeed.

Exact identities use integers and rational weights. The one-dimensional
quadratic bounds are also sampled numerically. No limiting exponent is
inferred from an orbit simulation.
"""
from collections import Counter
from fractions import Fraction as Fr
from math import exp, isclose, log
from random import Random

from verify_weighted_boost import digits, signed


def mixed_prefixes(b, rng, stats):
    D = b-1
    for p in (1, 2):
        for pp in (1, 2):
            for _ in range(100):
                k = rng.randrange(3, 7)
                l = k+p-pp
                h = k+9
                N, Ns = b**k, b**l
                P, B = b**h, b**(h-l)
                j = rng.randrange(N)
                q = rng.randrange(0, 2*b*Ns)
                time = j*(P//(N*b**p))
                t = rng.randrange(B//b**pp)
                assert P//(N*b**p) == B//b**pp
                d = signed(q, l, b)-digits(j, b)
                assert (d-q+j) % D == 0
                u = rng.randrange(5*b*B)
                assert signed(q*B+u, h, b)-digits(time+t, b) <= (
                    signed(u, h-l, b)-digits(t, b)+d)
                stats["upper prefix"] += 1
                u = rng.randrange((b-q % b)*B)
                assert signed(q*B+u, h, b)-digits(time+t, b) == (
                    signed(u, h-l, b)-digits(t, b)+d)
                stats["regular prefix"] += 1
                if b > 35:
                    continue
                r = Fr(4*b*b-1, 4*b*b)
                mu = sum(r**i for i in range(b))/b
                ws = r**signed(q, l, b)/mu**l
                wt = r**digits(j, b)/mu**k
                # Exact cancellation in the first term of (9).
                assert ws*r**(-d)*(b*mu)**(p-pp) == wt*Fr(Ns, N)
                stats["weight ratio"] += 1


def penalty(b, rng, stats):
    eps = 0.007
    L = log(b)
    kappa = 2*eps*L/b**4
    start = (1+5*eps)*L/b**2

    def data(lam):
        w = [exp(-lam*j) for j in range(b)]
        return log(sum(w)), sum(j*p for j, p in enumerate(w))/sum(w)

    def minimum(p, a):
        lam = start-kappa*a
        for _ in range(10):
            _, mean = data(lam)
            lam = start-kappa*(a+(p-1)*mean)
        W, mean = data(lam)
        return lam, W, mean, eps+a*lam+(lam-start)**2/(2*kappa)-(p-1)*W

    for p in (1, 2):
        for pp in (1, 2):
            for _ in range(30):
                a = rng.randrange(2*b, b*b-2*b)
                d = rng.randrange(-b, b+1)
                lam, W, mean, g = minimum(p, a)
                new, _, _, gp = minimum(pp, a+d)
                delta = d+(pp-p)*mean
                penalty = g+lam*d+(p-pp)*W-gp
                assert penalty >= kappa*delta**2/2-1e-12
                assert isclose(new-lam, -kappa*delta,
                               rel_tol=3*kappa*b*b, abs_tol=1e-15)
                stats["normalization"] += 1


def returns(b, rng, stats):
    D = b-1
    for _ in range(120):
        h = rng.randrange(6, 17)
        P = b**h
        Q = P//b
        j = rng.randrange(2*b)
        x = rng.randrange(P)
        q = rng.randrange(b)
        t = rng.randrange(Q//b)
        assert digits(x, b) == q+signed(x-q*Q, h-1, b)
        assert digits(j*(Q//b)+t, b) == digits(j, b)+digits(t, b)
        stats["short clock"] += 1
        U = b**(h-2)
        f = rng.randrange(1, b)
        V = f*b**h
        r = rng.randrange(P)
        i = rng.randrange(1, U)
        a = rng.randrange(b*b, 2*b*b)
        y = V-1-r
        C = V//b**2
        out = y+digits(y, b)+a-digits(C-i, b)
        assert V-1-out == r+digits(r, b)-a-2*D-digits(i-1, b)
        stats["square speed"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(85)
    counts = Counter()
    for base in (5, 6, 9, 14, 21, 32, 1000, 10**19+1):
        mixed_prefixes(base, gen, counts)
        returns(base, gen, counts)
    for base in (53, 97, 157, 682):
        penalty(base, gen, counts)
    print(dict(counts))
