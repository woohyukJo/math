"""Rational checks for EffectiveScales. No search over digital rivers."""
from fractions import Fraction as Q
from math import isqrt


def prime_product():
    total = Q(1)
    primes = 0
    for q in range(3, 256, 2):
        if any(q % i == 0 for i in range(2, isqrt(q)+1)):
            continue
        u = isqrt(q << 32)
        total *= max(Q(1), Q(u, u-(1 << 16))**64/q)
        primes += 1
    assert total < 2**448
    assert Q(1, 15) < 8*Q(69, 100)/64
    assert 1+256*Q(70, 100) < 2**8
    return primes


def constants():
    r = Q(1, 3)
    c = Q(1, 2)
    for j, shift in enumerate((6, 9, 10, 12), start=1):
        nr = 1-Q(1, 2**j)
        c = c*r*r/((2+7*c)*nr)
        assert c > Q(1, 2**shift)
        r = nr
    assert 48+6+9+10+12 == 85
    assert 2*(16*24*5+1) < 2**12
    assert 2**162*240*10**8 < 2**202


def polynomial_margins():
    # For p=9+u, the upper bound on M+t+l+14 is 254+95u+6u^2.
    # Its increment is 101+12u, smaller than the polynomial.
    assert 6*9**2-13*9-115 == 254 < 2**8
    assert 12*9-13 == 95 and 101 < 254 and 12 < 95
    assert 18*9+93 < 2**8 and 8*9+34 < 27*2**8//64
    assert 10 <= 2**4 and 4 <= 2**8//64
    # At p=10 the gap to the estimate 15p+68 is increasing thereafter.
    p = 10
    assert 15*p+68 < 6*p+34+(2*p-15)*(2*p+16)
    assert 8*p+8 > 15


def block(p):
    h, a = 2*p-8, 2*p+7
    l = (h-1).bit_length()
    t = a+l+5
    S = 2**(p-1)
    M = 2*a+h+28+(h-7)*(t+4)
    assert M == 6*p+34+(2*p-15)*(t+4)
    assert M+l+t+14 <= 6*p**2-13*p-115 <= S
    assert 3*(2*a+h+25) <= S
    assert 2*(t+9) <= 10*h
    assert 30+2*l+2*t <= 8*p+34 < Q(27*S, 64)
    assert 20+l+t+h+12+a <= 8*p+34
    assert 2**(94+2*t)*24*h**9 < 2**M
    assert 32*h <= 2**(t-a)
    # The integer-scale allocations used in the upper and lower transfers.
    assert (5*h+4)*Q(1, 2**(t-a)) < Q(3, 16)
    assert 2**(2*a+h+22) > 32*2**t
    return h, M


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    polynomial_margins()
    print("odd primes in the product", prime_product())
    print("first allocations (h, log2 N_6)", [block(p) for p in range(9, 15)])
    for p in range(15, 101):
        block(p)
