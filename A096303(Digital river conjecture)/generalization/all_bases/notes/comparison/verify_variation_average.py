"""Bounds for the sums with a derivative of bounded variation in VariationAverage."""
from fractions import Fraction as Q
from math import isqrt, prod

from verify_moving_frequency import S, PRIMES
from verify_slope_average import root_upper
from verify_tapered_average import denominator

B = 2**38
TOP = 2**42
PI = Q("3.14")
W, L = Q("2.5"), Q("22.8")
K = 320
MAX_A, MAX_F = 79, 14


def divisor_bounds():
    assert prod(PRIMES[:12]) > TOP
    maxima = []
    for r in range(1, 12):
        total, euler = denominator(r, 1920)
        one = prod(Q(p, p-1) for p in PRIMES[:r])
        mixed = prod(1+Q("1.415")/(p-1) for p in PRIMES[:r])
        mixed /= Q(isqrt(2**(r-1)*S*S), S)
        coeff = 2*L*euler+(2*root_upper(6)*Q("2.7")*min(mixed, one)
                          + Q("4.83")*one)/PI
        assert coeff < MAX_A and total/PI < MAX_F
        maxima.append((coeff, total/PI))
    assert Q("1.415")**2 > 2
    print("band coefficients", *[-(-max(x)//1) for x in zip(*maxima)])


def kernel():
    assert PI*K > 1000
    assert (1+Q("5.78")/4096)**4096 > K
    assert (2+Q("5.78"))/PI < W and 16*K < (PI*L)**2
    assert Q(2*K*2**19, B//128)/PI < 1
    assert Q(1,2)+Q(6,128) < Q(".55")
    assert Q(".55")*Q(22,7) < Q("1.8")
    assert Q(1,3)/(1-Q("1.8")**2/6)**2 < 2
    assert 6*Q(22,7) < 20
    assert 3*root_upper(Q(1,128*B)) < Q(".01")/(2*Q(22,7))
    assert 10*K*32 < B//100
    assert 2*(1+42*Q(".694"))+2 < Q("62.5")


def cost(H, c, v, e):
    # Error times sqrt(b) through duration t is at most rate*t+fixed.
    core = 2*MAX_A*c/3+MAX_F*H
    per_var = Q("1.01")/(2*PI)*(2*MAX_A/c+MAX_F*H/c**2)+Q(".01")
    boundary = 2*W+(Q("62.5")*W+2*H*L/c)/PI
    return core+per_var*v+1, boundary+per_var*e+8


def table():
    # Upper bounds H, v, e for the absolute slope and the variation v*t+e.
    # The last column is the factor c in the cutoff.
    data = [
        ("-4.23", "-3", "4.8", "11", "5", "3"),
        ("-3", "-2", "3.6", "8.5", "5", "2.6"),
        ("-2", "-1.25", "2.6", "6.5", "5", "2.2"),
        ("-1.25", "-.975", "1.8", "5", "5", "1.9"),
        ("-.975", "-.55", "1.53", "4.45", "5", "1.8"),
        ("-.55", ".5", "2.05", "3.6", "7.2", "1.8"),
        (".5", ".65", "2.2", "3.4", "4.7", "1.7"),
        (".65", "1", "2.55", "4.1", "4.7", "1.8"),
        ("1", "2", "3.55", "6.1", "4.7", "2.3"),
        ("2", "4.23", "5.8", "10.56", "4.7", "3"),
    ]
    last = Q("-4.23")
    ceilings = [775, 814, 917, 934, 928, 950, 908, 921, 844, 788]
    for row, ceiling in zip(data, ceilings, strict=True):
        a, b, H, v, e, c = map(Q, row)
        assert a == last
        last = b
        assert max(abs(a+Q(".5")), abs(b+Q(".5")))+Q("1.05") <= H
        if a >= Q(".5"):
            assert v >= 2*(b+Q("1.05")) and e >= Q("4.65")
        elif b <= -Q(".55"):
            assert v >= Q("2.5")-2*a and e >= Q("4.95")
        else:
            assert a >= -Q(".55") and b <= Q(".5")
            assert v >= Q("3.6") and e >= Q("7.15")
        if b <= -Q(".975"):
            fee = 1+Q("2.725")/(-b-Q(".05"))
        elif a >= Q(".65"):
            fee = 1+Q("1.725")/(a-Q(".05"))
        else:
            fee = Q("4.2")
        rate, fixed = cost(H, c, v, e)
        burden = fee*rate+fixed
        assert burden <= ceiling < 980
        print(row[0], row[1], "charge", -(-burden//1))
    assert last == Q("4.23")
    for p, cap in [(38, ".0029"),(40, ".00195")]:
        assert Q(".001")+Q(980, 2**(p//2))+Q(100,B) < Q(cap)
    rate, fixed = cost(Q(2), Q(1), Q(0), Q("1.1"))
    print("initial cost", -(-(rate+fixed)//1))
    assert rate+fixed < 210


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    divisor_bounds()
    kernel()
    table()
