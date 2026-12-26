"""Rational checks of the exponential grid inequalities."""

from collections import Counter
from fractions import Fraction as F
from random import Random


def derivative(counts):
    # Bound the product (1+t) exp(-t/2) by 2 as in the proof.
    for m in range(1,101):
        z = F(m,100)
        for k in range(101):
            extra = F(k,100)*F(2,100)*z
            rhs = (1-z/2)**2
            lhs = (1-z/4)*(1-z+extra)
            assert rhs-(1-z/4)*(1-z) == z/4
            assert lhs < rhs
            assert 1 <= (1-z/4)/(1-z/2) <= F(3,2)
            counts["derivative bounds"] += 1


def drop(counts):
    for K in (100, 1000, 10000):
        for m in range(1,501):
            R = F(K*m,25000)
            # Integral of the affine lower bound on [0,R].
            first = 1/R+F(1,K)
            last = (1-3*R/(2*K))/R+F(1,K)
            integral = R*(first+last)/2
            assert integral == 1+R/(4*K) and integral > 1
            counts["integrated drops"] += 1


def telescoping(rng, counts):
    for _ in range(500):
        total, changes, prev = F(0), 0, rng.randrange(100)
        den = max(1,prev)
        for i in range(40):
            nextden = den+rng.randrange(3)
            if prev and rng.randrange(6):
                nxt = rng.randrange(prev)
                du = 0
            else:
                nxt = rng.randrange(nextden+1)
                du = 1
            weight = F(den,1+den)
            charge = 1-weight
            assert du >= charge+weight*(F(nxt,nextden)-F(prev,den))
            total += charge
            changes += du
            prev, den = nxt, nextden
            counts["normalized steps"] += 1
        assert changes >= total-1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    derivative(stats)
    drop(stats)
    telescoping(Random(49),stats)
    print(dict(stats))
