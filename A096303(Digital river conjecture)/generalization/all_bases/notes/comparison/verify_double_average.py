"""A twice-smoothed Fourier coefficient and reciprocal slopes in DoubleAverage."""
from fractions import Fraction as Q
from math import isqrt, prod

from verify_moving_frequency import S, PRIMES
from verify_slope_average import root_upper
from verify_tapered_average import denominator

B = 2**34
TOP = 2**36
PI = Q("3.14")
W, L = Q("2.5"), Q("15.7")
K = 320
MAX_A, MAX_F = 56, 14


def divisor_bounds():
    assert prod(PRIMES[:10]) > TOP
    maxima = []
    for r in range(1, 10):
        total, euler = denominator(r, 1920)
        assert denominator(r, 960)[0]/PI < 12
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
    assert (2+Q("5.78"))/PI < W
    assert Q(2*K*2**17, B//128)/PI < Q('.5')
    assert Q(1, 2)+Q(6, 128) < Q(".55")
    assert Q(".55")*Q(22, 7) < Q("1.8")
    assert Q(1, 3)/(1-Q("1.8")**2/6)**2 < 2
    assert 6*Q(22, 7) < 20
    assert Q("3.3")*root_upper(Q(1, 128*B)) < Q(".01")/(2*Q(22, 7))
    assert 10*K*32 < B//100
    assert 2*(1+36*Q(".694"))+2 < Q("54")


def cost(H, c, v, e):
    # Error times sqrt(b) through duration t is at most rate*t+fixed.
    F = 12 if H <= 3 else 14
    core = 2*MAX_A*c/3+F*H
    per_var = Q("1.01")/(2*PI)*(2*MAX_A/c+F*H/c**2)+Q(".01")
    boundary = 2*W+(Q("54")*W+2*H*L/c)/PI
    return core+per_var*v+1, boundary+per_var*e+8


def smooth():
    def polynomial(y):
        u = y*y
        return 1-u/6+u**2/120-u**3/5040+u**4/362880
    h = Q("1.55")
    x = h*h
    assert x < PI and Q(".06") < polynomial(x)**2 < Q(".08")
    assert 1/(1+PI)**2 < Q(".06")
    assert x**2/30+x**6/45360 < Q(1, 3)
    n = 400
    initial = sum(min(Q(1), polynomial((h*i/n)**2)**2)
                  for i in range(n))*2*h/n
    edge = Q("1.88")
    tail = 2*(edge-h)*Q(".08")+Q(2, 3)/edge**3
    assert 20*(initial+tail) < PI*L
    assert 2/PI/Q(".0016") <= 400
    assert max(Q(i+1, 100)*polynomial(Q(i, 100))**2 for i in range(125)) < Q(".8")


def table():
    data = [
        ("-4.23", "-3", "4.8", "11", "5", "3.3"),
        ("-3", "-2.6", "3.6", "8.5", "5", "2.9"),
        ("-2.6", "-2.35", "3.15", "7.7", "5", "2.7"),
        ("-2.35", "-2.25", "2.9", "7.2", "5", "2.7"),
        ("-2.25", "-1.7", "2.8", "7", "5", "2.5"),
        ("-1.7", "-.55", "2.25", "5.9", "5", "2.3"),
        ("-.55", ".5", "2.05", "3.6", "7.2", "2.2"),
        (".5", "1.6", "3.15", "5.3", "4.7", "2.3"),
        ("1.6", "2", "3.55", "6.1", "4.7", "2.6"),
        ("2", "2.95", "4.5", "8", "4.7", "3"),
        ("2.95", "4.23", "5.8", "10.56", "4.7", "3")
    ]
    last = Q("-4.23")
    caps = [447, 421, 442, 440, 477, 440, 411, 473, 386, 405, 425]
    for row, cap in zip(data, caps, strict=True):
        a, b, H, v, e, c = map(Q, row)
        assert a == last
        last = b
        assert max(abs(a+Q(".5")), abs(b+Q(".5")))+Q("1.05") <= H
        if a >= Q(".5"):
            assert v >= 2*b+Q("2.1") and e >= Q("4.65")
        elif b <= Q("-.55"):
            assert v >= Q("2.5")-2*a and e >= Q("4.95")
        else:
            assert (v, e) == (Q("3.6"), Q("7.2"))
        rate, fixed = cost(H, c, v, e)
        fee = Q(2)
        if a >= Q("1.6") or b <= Q("-2.25"):
            m = a-Q(".55") if a > 0 else -b-Q("1.55")
            r = b+Q("1.05") if a > 0 else -a+Q("1.05")
            j = Q("2.125") if a > 0 else Q("1.125")
            d = Q("1.1")/(m*(m+Q("1.1")))
            assert 1-Q(".1")*r*d > 0
            fee = (1+Q(".1")*(1/m+j*d))/(1-Q(".1")*r*d)
        assert rate*fee+fixed < cap <= 477
        print("cost range and upper charge", row[0], row[1], cap)
    assert last == Q("4.23")
    assert sum(cost(Q(2), Q("1.1"), 0, Q("1.1"))) < 162
    for p, eta in ((34, ".00525"), (35, ".00420")):
        assert Q(".0016")+Q(477, isqrt(2**p))+Q(100, B) < Q(eta)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    divisor_bounds()
    kernel()
    smooth()
    table()
