"""Checks for FractionalTracking, FastTrialGap and UnitMesh.

All astronomical quantities are kept as exponents. These checks do
not execute the search over base-dependent orders.
"""
from fractions import Fraction as F
from random import Random

from verify_four_unit_survival import digits


def scales():
    b = 128
    r = F(9, 10)
    assert 10*r**22 < F(99, 100) < 1-F(1, b**3)
    assert 9*r**5 > 1+F(1, b**3)
    assert r**128 < F(1, 10000)
    assert (1+F(1, b**3))*(r**-5-r**2) < (1-F(1, b**3))*(1-r**128)
    for b in range(128, 4097):
        D = b-1
        L = b**5
        H = b**40
        N = b**16
        assert D*(L//2-3)-1-b >= 6*b**5
        assert b**3 > (b+1)*(4+4*b)+1
        assert H//2 > 10*b**20+4
        assert H > 2*L and 4*D < H
        assert 2*b**4*(4*b**4+2)*(L+70)+b**3+L+102 < N-5
        assert b**25 > 5*b*N+40
        assert b*(100*(b+2*b**6))**2 < b**29
        assert 20*b**2 < H
        assert 12*D*(H+2) < b*(H//2+2)**12
        assert (b+2)**3 < b**5
        assert (b-3)*10 <= b**2
        assert 2*int.bit_length(b)+2 <= b//5
        # 2^b < (3/2)^(b^5) is enough for all tiny tail estimates.
        assert b**5 > 2*b and b**20 < 2**(2*b)
    for b in range(128, 513):
        assert b**25 < 20**b
        assert 200*20**b+2 < b**(b-3)
        assert 2**(2*b)*b**10 < (F(3, 2))**(b*b)


def chart(b, rng):
    D = b-1
    s = lambda y: digits(y, b)
    for v in (0, 1):
        h = rng.randint(8, 18)
        n = h-v
        q = h+rng.randint(0, 4)
        a = rng.randint(-b, b//2+1)
        k = rng.randint(1, b-1)
        y = k*b**q
        clock = k*b**(q-v)
        i = rng.randrange(clock)
        z = rng.randrange(y)
        assert s(clock-1-i)-s(y-1-z) == s(z)-D*v-s(i)
        assert (y-clock) % D == 0
        m = q-rng.randint(1, 4)
        Z = b**m
        z = rng.randrange(Z)
        assert D*q-1-s(z)+a == s(Z-1-z)+D*(q-m)+a-1
        l = rng.randrange(1, b)
        x = rng.randrange(l*b**h)
        t = rng.randrange(l*b**n)
        assert s((b-l)*b**h+x) == b-l+s(x)
        assert s((b-l)*b**n+t) == b-l+s(t)
        assert ((b-l)*(b**h-b**n)) % D == 0
        assert s(t+1) <= s(t)+1
        assert (x-(t+1)+a+1-1) % D == (x-t+a-1) % D

    # Marker origins with a preceding zero and a single free time digit.
    level = rng.randint(10, 22)
    d = rng.randint(3, level-4)
    y = rng.randrange(b**(d-1))*b**(level-d+1)
    t = rng.randrange(b**(d-2))*b**(level-d+2)
    step = b**(level-d)
    assert s(y+step) == s(y)+1
    for j in range(-1, 4):
        m = b**(level-d-j)
        assert s(t+m) == s(t)+1
        i = rng.randrange(m)
        assert s(t+i) == s(t)+s(i)
    prefix = rng.randrange(b*b)
    shifted = prefix*b**level+t
    assert s(shifted) == s(prefix)+s(t)
    assert s(shifted+step) == s(shifted)+1
    assert s(shifted+2*step) == s(shifted)+2
    assert s(shifted+b*step) == s(shifted)+1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    scales()
    rng = Random(515)
    for b in (128, 129, 130, 141, 256, 1024, 4095, 4096, 10**7+9):
        for _ in range(200):
            chart(b, rng)
    print("3969 arithmetic ranges and 1800 pairs of mesh charts passed.")
