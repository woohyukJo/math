"""Scalar bounds for CenteredAverage, assuming FrequencyGrid, table (1)."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from verify_frequency_grid import PI, BOUNDS, SQ, W, L, K, up

B = 2**30
MEAN = [
    (32, 108, 9), (64, 68, 14), (128, 43, 22), (192, 33, 28),
    (256, 27, 34), (384, 21, 44), (512, 17, 53), (576, 16, 57),
    (640, 15, 61), (768, 13, 68), (896, 12, 75), (1024, 11, 81),
    (1152, 10, 88), (1200, 10, 90), (1500, 8, 103),
    (2000, 7, 123), (2500, 6, 141), (3000, 5, 158), (4000, 4, 188),
    (5000, 4, 215), (6000, 3, 239), (8000, 3, 284), (10000, 2, 322),
    (12000, 2, 355), (16000, 2, 420),
]


@lru_cache(None)
def mass(h):
    n = 20*h
    total = 0
    # Squared sine quotient with the same polynomial as in FrequencyGrid.
    for k in range(1, n+1):
        a = d = 1
        for j in range(50, 0, -1):
            d *= h*h*(2*j)*(2*j+1)
            a = d-k*k*a
        a = abs(a)*h*h*102*103+k**102
        d *= h*h*102*103
        v = k//(k & -k)
        total += up((isqrt(v*SQ*SQ)+1)*a**2, k*d**2)
    return (Q(total, SQ)+Q(2*h*h*SQ, 3*n*isqrt(n*SQ*SQ)))/PI


def mean():
    for p, h, d in MEAN:
        assert 1/(h*PI)+p*mass(h)/isqrt(B) < Q(d, 1000), (p, d)
    print("full mean bounds", len(MEAN))


def endpoints():
    # The centered triangular time average has length floor(sqrt(b)/8).
    assert isqrt(B)//8 == 4096
    assert Q(4*2**17*4097, 4096) < 525000
    assert (1+Q("13.2")/8192)**8192 > 525000
    assert 1+4+2*Q("13.2")+Q("1.01") < 33
    assert Q(4097, 4096) < Q("1.01")
    assert 2*W/4096+(33*W+Q("1.5")*L)/PI < Q("25.3")
    assert Q(1, 24)+Q(6, 256*isqrt(B))+Q(220, isqrt(B)) < Q(".1")
    assert Q(128**2*4*K*K, isqrt(B)**3)/PI+Q(12, isqrt(B)) < Q(".01")
    assert Q(10*2*K, B) < Q(".01")
    assert Q(4, isqrt(128*B)) < Q(".01")/(2*Q(22, 7))
    assert Q(1, 2)+Q(6, 128) < Q(".55")
    assert Q(".55")*Q(22, 7) < Q("1.8")
    assert Q(1, 3)/(1-Q("1.8")**2/6)**2 < 2
    assert 1/(K*PI)+Q(3, 4*isqrt(B))+Q(10, B) < Q(".001682")


def factor(a, b, d):
    two = Q(2)
    if not (a > Q("1.5")+d or b < -Q("1.5")-d):
        return two
    m = a-Q(".5")-d if a > 0 else -b-Q("1.5")-d
    l = b+1+d if a > 0 else -a+1+d
    j = Q("2.125") if a > 0 else Q("1.125")
    step = 1/(m*(m+1))
    if 2*d*l*step >= 1:
        return two
    return min(two, (1+2*d*(1/m+j*step))/(1-2*d*l*step))


def costs(a, b, d, p, *, bounds=BOUNDS, fixed=Q("25.4")):
    H = max(abs(a+Q(".5")), abs(b+Q(".5")))+1+d
    assert H < 6
    if a >= Q(".5")+d:
        v, e = 2*(b+1+d), Q("4.25")+6*d
    elif b <= -Q(".5")-d:
        v, e = 2+6*d-2*a, Q("4.25")+10*d
    else:
        v = max(3+12*d, 2+6*d-2*a, 2*(b+1+d))
        e = Q("6.25")+18*d
    q = factor(a, b, d)
    table = bounds[p]
    # A finite choice of slope cutoffs for the whole cost interval.
    choices = []
    for j in range(20, 81):
        c = Q(j, 20)
        if 2*H > 3*c:
            continue
        index = 0 if 4*H <= 5*c else 2
        A1, A2 = Q(table[index], 10), Q(table[index+1], 10)
        per_var = Q("1.01")*A2/(2*PI*c)+Q(".01")
        R = c*A1+per_var*v+Q(".01")
        J = fixed+per_var*e
        choices.append((q*R+J+Q(".75"), c))
    return min(choices)


def charge(p, d, **params):
    return max(costs(Q(i, 20), Q(i+1, 20), d, p, **params)+(i,) for i in range(-85, 85))


def check():
    for p, d, target in [(1, 14, 152), (64, 22, 144), (128, 34, 139),
                         (256, 53, 133), (512, 57, 118)]:
        value, c, i = charge(p, Q(d, 1000))
        print("P, discrepancy in thousandths, charge ceiling, worst cell", p, d, -(-value//1), i)
        assert value < target
    v = Q("1.01")*Q("47.1")/(2*PI*Q("1.5"))+Q(".01")
    assert Q("1.5")*Q("16.8")+Q(".01")+Q("25.4")+Q("1.12")*v < 58


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    mean()
    endpoints()
    check()
