"""Exact rational and digit identities for SpeedEnvelope.

The constants in the asymptotic argument are not fitted from these examples.
"""

from collections import Counter
from fractions import Fraction as Q
from random import Random

from verify_critical_passages import s


def prefixes(b, rng, stats):
    D = b-1
    h = 4
    P, R = b**h, b**(h-1)
    m0 = b//6
    T = (b+m0-1)//m0
    for i in range(m0):
        first, last = i*b//m0, (i+1)*b//m0
        assert b//m0 <= last-first <= T
        for _ in range(20):
            j = rng.randrange(T)*b+rng.randrange(first,last)
            q = rng.randrange(T*b)
            x = rng.randrange(b**(h+1))
            u = rng.randrange((last-j % b)*R)
            a = rng.randrange(-b,b+1)
            new = a+s(q+1,b)-s(j,b)
            bound = new+s(x,b)-s(u,b)
            step = a+s((q+1)*P+x,b)-s(j*R+u,b)
            assert step <= bound and (step-bound) % D == 0
            assert (new-(a+(q+1)*P-j*R)) % D == 0
            assert new <= a+(q % b)-first+T+1
            stats["subintervals"] += 1
            if step < bound:
                stats["strict after a carry"] += 1


def log_bound(x, lam):
    t = max(0,1-x)
    return x-1-lam*t-t*t


def tangents(stats):
    for k in range(12):
        x = Q(k,12)
        for lam in (Q(5,4), 20, 150):
            slope = 1+lam+2*(1-x)
            for i in range(-54,55):
                z = Q(i,54)
                loss = min(z*z,(1-x)**2)
                assert log_bound(x+z,lam) <= log_bound(x,lam)+slope*z-loss
                stats["supporting lines"] += 1


def period(stats):
    # Endpoints, displacement and separation on the early clock interval.
    for n in range(4,100):
        rho = Q(1,n)
        bad = rho**2/1000
        for j in range(5,11):
            distance = rho*j/10
            upper = (1-rho)*distance+12*bad
            lower = distance-2*rho**2/100
            assert lower > upper
            stats["separation inequalities"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    rand = Random(48)
    for base in range(18,89):
        prefixes(base, rand, counts)
    tangents(counts)
    period(counts)
    print(dict(counts))
