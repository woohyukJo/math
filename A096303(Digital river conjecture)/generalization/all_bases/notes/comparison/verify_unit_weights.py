"""Exact inequality and prefix checks for UnitWeights."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_third_passage import digit_sum


def tail(b, m, tally):
    # Bracket the root of (1-y^b)y^m = 1-y strictly enough to
    # compare the tail masses by independent rational bounds.
    bits = 2*b+18
    lo, hi = 0, 2**bits
    while hi-lo > 1:
        a = (hi+lo)//2
        y = F(a, 2**bits)
        if (1-y**b)*y**m < 1-y:
            lo = a
        else:
            hi = a
    l, h = F(lo, 2**bits), F(hi, 2**bits)
    assert (1-l**b)*l**m < 1-l
    assert (1-h**b)*h**m >= 1-h
    assert (1-h**b)/(1-h)-l < (1-l**(m+1))/(1-l)
    tally["tail masses"] += 1


def weights(b, rng, tally):
    for _ in range(45):
        r = F(rng.randrange(78, 100), 100)
        delta = rng.randrange(max(1, min(15, b-4)))
        if r**(-delta-2)+r**b >= 1+r:
            continue
        z = r*r
        L = (1-r**b)/(1-r)
        Lz = (1-z**b)/(1-z)
        assert Lz < L and Lz*z**delta > 1
        tally["squared weights"] += 1
        m = rng.randint(0, delta)
        W = rng.randint(1, min(16, b-1))
        if r**(-delta-2)+r**b < 1+r**W:
            assert r**(-m)+r**b < r+r**W
            assert (1-r**W)+r**(-m)*(1-r**(m+1)) < 1-r**b
            tally["unit caps"] += 1
        if m and r**(-delta-2)+r**b < 1+r**(m+1):
            assert r**(1-m)+r**b < r+r**(m+1)
            assert (1-r**(m+1))+r**(1-m)*(1-r**m) < 1-r**b
            tally["first cells"] += 1


def translations(b, rng, tally):
    def s(x):
        return digit_sum(x, b)
    for _ in range(70):
        Q = b**rng.randrange(4, 13)
        R = Q//b
        c = rng.randrange(-b, b)
        m = rng.randint(0, (b-6)//2)
        a = c+m
        W = rng.randint(m+2, b-m-4)
        ell = m+1 if m else 0
        k = rng.randrange(W-ell)
        assert k+1+ell <= W
        t = rng.randrange(Q-m*R)
        x = rng.randrange(Q)
        assert a+s(Q+x)-s(Q+m*R+t) == c+s(x)-s(t)
        j = rng.randrange(b)
        u = rng.randrange(Q-(m+1)*R)
        expected = c-(b-1)*(j == b-1)
        assert a+s((j+1)*Q+x)-s(j*Q+(m+1)*R+u) == expected+s(x)-s(u)
        d = rng.randint(k+2, b)
        i = rng.randrange((d-k)*Q)
        y = rng.randrange((d-k)*Q)
        assert a+s(k*Q+y)-s(k*Q+i) == a+s(y)-s(i)
        tally["translated prefixes"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rng, tally = Random(297), Counter()
    for b in range(11, 111):
        weights(b, rng, tally)
        translations(b, rng, tally)
        if b <= 23 or b % 20 == 0:
            for m in (1, 2, b//3, b-3):
                tail(b, m, tally)
    print(dict(tally))
