"""Progression weights and the numerical full-mean bounds in CosetEnergy."""
from fractions import Fraction as Q
from math import isqrt

from verify_crossing_potential import log_bounds
from verify_frequency_grid import PI

UP = Q(355,113)
B = 2**24
K = 88


def profile(m, conductors):
    # In a p^a component give the character conductor p^c.
    factors = []
    v = m
    for p in range(2, m+1):
        if v % p:
            continue
        q = 1
        while v % p == 0:
            q *= p
            v //= p
        factors.append((p, q))
    assert len(factors) == len(conductors)
    weights = {1: Q(1)}
    for (p, q), u in zip(factors, conductors):
        assert q % u == 0 and u > 0
        if u > 1:
            terms = {q//u: Q(1)}
        else:
            terms = {q//p: Q(1,p), q: Q(p-2,p)}
        weights = {d*e: w*y for d, w in weights.items() for e, y in terms.items()}
    return weights


def local_checks():
    for p in (2,3,5,7,11):
        for a in range(1,5):
            q = p**a
            for j in range(a+1):
                u = p**j
                weights = profile(q, (u,))
                assert sum(weights.values()) <= 1
                for t in range(a+1):
                    k = p**t
                    if not j:
                        v = (q*(p-1)//p if t == a else -q//p if t == a-1 else 0)**2
                    else:
                        v = q*q//u if t == a-j else 0
                    assert Q(v, q) <= sum(d*w for d,w in weights.items() if k % d == 0)
    for m, us in ((45, (3, 1)), (189, (1, 7)), (1155, (3, 1, 7, 1)),
                  (3*5*7*11*13, (1, 1, 1, 1, 1))):
        w = profile(m, us)
        assert sum(w.values()) <= 1
        for t in (1, 2, 3, 5, 15, 19, 31, 52, 127, 200, 4096):
            assert sum(d*y*(t//d) for d,y in w.items()) <= t


def constants():
    assert 2*Q(5,4)/(PI/2)**3 < 2*PI/3
    assert 2*Q(5,3)/PI < PI
    assert 4*Q(5,4)/PI**2 < Q(".8")
    lo, hi = log_bounds(Q(2))
    assert Q(".8") < Q("1.5")-hi < Q("1.5")-lo < Q(".81")


def up(x, bits=40):
    return Q(-(-x*2**bits//1), 2**bits)


def reciprocal(i, d, eps):
    # Increasing unwrapped argument on [i/100,(i+1)/100].
    m = Q(i,100)-Q(".5")-d
    M = Q(i+1,100)+Q(".5")+d
    v = 1+(M-Q(".5"))/(1+1/(2*M))
    e = Q(4,25)
    assert e >= Q(1,8)*(1+1/M)/(1+1/(2*M))
    lo, hi = log_bounds(1+1/m)
    assert 0 < m*lo < m*hi < 1
    # Primitive oscillation of the decreasing reciprocal.
    hi = up(hi)
    z = -up(-m*lo)
    w = up(log_bounds(1/z)[1]-1+z)
    best = Q(2)
    for n in range(3, 41):
        k = Q(n,20)
        loss = eps*(k*v+(hi-1/v)/k)/2
        cost = 2*d/v+eps*(k*(1+e)+(w+e/(v*v))/k)/2
        if loss < 1:
            best = min(best, (1+cost)/(1-loss))
    return best


# Ceilings in millionths for the rows in Section 4.
TABLE = {
    4: (2106, 202618, 13259, 1023471),
    8: (4452, 472730, 26518, 1048042),
    16: (8651, 1012955, 53036, 1099145),
    24: (12501, 1553180, 79553, 1153472),
    32: (16130, 2093405, 106071, 1211539),
    40: (19597, 2633630, 132588, 1273852),
    48: (22935, 3173855, 159106, 1340966),
}


def rows():
    for p, limits in TABLE.items():
        h = isqrt(B)//(p-1)
        r = Q(p-1,isqrt(B))
        d = Q(2*p,B)+(1/Q(h)+r*(log_bounds(Q(h))[1]+Q(".81")+Q(1,30*h*h)))/PI
        ds = UP*K*(r+Q(2*p,B))
        rms = Q(p,isqrt(B))*Q(13577,1000)
        assert Q(13577,1000)**2 >= Q(2*K,3)*UP
        q = max(reciprocal(i,up(d),rms) for i in range(93,154))
        record = tuple(-(-10**6*x//1) for x in (d, ds, rms, q))
        assert all(x <= y for x, y in zip(record, limits, strict=True))
        print(p, h, *record)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    local_checks()
    rows()
