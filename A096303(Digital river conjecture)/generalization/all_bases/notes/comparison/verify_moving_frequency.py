"""Common scalar certificate for MovingFrequency."""
from fractions import Fraction as Q
from math import isqrt, prod

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
K = 1700
M = 20*K
S = 1 << 50


def divisor_estimate():
    assert prod(PRIMES)*59 > 2**64
    smooth = [1]
    for p in PRIMES:
        new = []
        for d in smooth:
            u = d
            while u <= M:
                new.append(u)
                u *= p
        smooth = new
    assert len(smooth) == len(set(smooth))
    # Euler sum of g**(-3/2), rounded up; subtract the part g <= M.
    euler = Q(1)
    for p in PRIMES:
        low = isqrt(p*S*S)
        euler *= Q(p*low, p*low-S)
    assert euler < 2
    removed, first = 0, 0
    for g in smooth:
        low = isqrt(g*S*S)
        removed += S*S//(g*(low+1))
        j = (M//g).bit_length()
        first += -(-S*S*(200+70*j)//(100*low))
    total = Q(first, S) + 2*M*(euler-Q(removed, S))
    assert total < 260
    return len(smooth), -(-total.numerator//total.denominator)


def scalar():
    assert (1+Q(1, 512))**(8*512) > K
    assert 64*Q(".694") < 45
    assert Q(1, 3)*(2+8) <= Q(10, 3)
    assert 16*K < (3*56)**2
    assert 8**2*12**2*20 < (9*48)**2
    assert 20*K < 185**2
    # log(3) < 1.1, hence log((1+x)/(1-x)) <= 2.2 x at x<=1/2.
    assert (1+Q("1.1")/4096)**4096 > 3
    rest = Q(10, 3)*(188+72)+48*56+Q("6.6")/3*8*185+Q(20, 3)*260
    assert rest+20 < 9000
    return rest


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("small smooth denominators and total upper bound", divisor_estimate())
    print("normalized contributions before the rounding allowance", scalar())
