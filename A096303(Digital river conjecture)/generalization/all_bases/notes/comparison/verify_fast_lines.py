"""Arithmetic checks for TwoWeights, FastLines and SupportedRecords."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_bernoulli_lines import measure
from verify_third_passage import digit_sum as s


def point_masses(b, results):
    D = b-1
    for r in (F(3, 4), F(7, 8)):
        L = (1-r**b)/(1-r)

        def V(x):
            return measure(x, b, r, L)

        for k in range(1, 12):
            B = b**k
            u = F(1, B)
            assert V(u) == 1/L**k
            assert V(1)-V(1-u) == r**(D*k)/L**k
            assert V(1+u)-V(1) == r/L**k
            assert V(b)-V(b-b*u) == L*(V(1)-V(1-u))
            z = F(1, b+1)
            h = int(z*B)
            assert s(h, b) == D*(k//2)
            assert min(z*B-h, h+1-z*B) >= z
            assert V(F(h+1, B))-V(F(h, B)) == r**(D*(k//2))/L**k
            results["masses"] += 1
    for p1, p2 in ((3*b*b, 2*b), (F(5, 4), F(1, 8))):
        def exponent(p, z):
            return (p+z)/(p+F(D, 2))

        assert exponent(p1, D) < exponent(p2, D)
        assert exponent(p1, 0) > exponent(p2, 0)
        results["orders"] += 1


def support(b, results):
    D = b-1
    lo, hi = (D+1)//2+3, (b+1)//2+8
    assert 8*b*D < F(2*b-1, 2)*F(2*b-3, 2)**2
    assert 1-lo+2*b > hi and b*b > 6*hi
    assert 3*D*121 <= 30*b*b
    assert F(4, 5)*F(121, 111) < F(874, 1000) < F(7, 8)-F(2, 4000)
    assert 1+(D+hi+D-1)//D <= (4 if b < 18 else 3)
    for w in range(2, 12):
        assert 3*b**w-2*(w-1)*b*b >= b*b
        assert b**(w-1) > 6*(w-1)+2
        assert w*D*121 <= 20*b**w
        B = b**w
        delta = B - B//2 - w*D
        assert 3*delta >= B and 4*(delta-1) >= B-1
        assert 8*(2*(B-1)**2+2*delta*(B-1)+delta*(delta-1)) >= 22*(B-1)**2
        results["support"] += 1


def stationary(b, results):
    D, A = b-1, (b+1)//2
    for v in (2, 3, 7):
        M = b**v
        c = M-(v-2)*D-A
        for z in range(b+1-A, b+D-A+1):
            z1 = z+s(z, b)-A
            assert b+1-A <= z1 <= b+D-A
            for t in [0, 1, b-1, b**6, 2*b**8-1]:
                x = t*M+M-b*b+z
                assert x+s(x, b)+c-s(t, b) == (t+1)*M+M-b*b+z1
                assert (x-t+c-1-(z-A)) % D == 0
            results["stationary"] += 1


def transfers(b, rng, results):
    D = b-1

    def signed(x, B):
        return s(x % B, b)+x//B

    for _ in range(180):
        v, n, c = rng.randint(-3, 6), rng.randint(7, 17), rng.randint(-b, 3*b)
        S, L = b**n, b**(n+v)
        j = rng.randint(1, D)
        i, z = rng.randrange(-S, S), rng.randrange(-L, L)
        t, x = j*S+i, j*L+z
        x1 = x+s(x, b)+c-s(t, b)
        assert x1-j*L == z+signed(z, L)+c-signed(i, S)
        assert (x-t+c-1-(z-i+c-1)) % D == 0
        if x < b*L and t < b*S:
            y = b*L-1-x
            assert b*L-1-x1 == y+s(y, b)-c-D*v-s(b*S-1-t, b)
        lead, w = rng.randrange(10), rng.randrange(40)
        t, x = S-lead, L+w
        tag = pow(2, lead, D)*(lead+w+c-1) % D
        assert tag == pow(2, lead, D)*(x-t+c-1) % D
        results["transfers"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, tally = Random(266), Counter()
    for b in range(2, 40):
        point_masses(b, tally)
        if b >= 3:
            transfers(b, rng, tally)
    for b in range(11, 5011):
        support(b, tally)
        if b <= 100:
            stationary(b, tally)
    print(dict(tally))
