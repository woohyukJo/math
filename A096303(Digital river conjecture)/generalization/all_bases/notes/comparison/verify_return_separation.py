"""One-period expansion and the two sign areas of ReturnSeparation."""
from fractions import Fraction as Q

from verify_digit_profile import first_hits, width_series, activation

B = 2**28
R = Q(".00071")
ROWS = [
    (1, ".044", ".092", ".158", ".017"),
    (192, ".060", ".081", ".171", ".0175"),
    (320, ".081", ".069", ".188", ".013"),
    (512, ".093", ".062", ".200", ".011"),
]


def area(delta, low, high, x):
    a, b = Q(".581")-2*delta, Q(".582")+2*delta
    n = 65536
    assert (1+(a-low)/n)**n > 1+a
    assert (1-(b-high)/n)**(-n) < 1+b
    large = 1+(1+2*delta)/a
    small = 1+(1-2*delta)/b
    assert Q(".082")+delta+Q(".10") < Q(".5")-delta
    assert Q("1.082")+delta+Q(".10") < Q("1.5")-delta

    def upper(t):
        j = 0
        while t*large+high < 1:
            t *= large
            j += 1
        assert j >= 2
        return Q(1, j-1)

    def lower(t):
        if not t:
            return Q(0)
        s = t
        j = 2
        while s < 1+t:
            s *= small
            j += 1
        return Q(1, j+1)

    parts = 100
    length = min(low-x, Q(".10"))
    left = x*sum(upper(j*x/parts) for j in range(1, parts+1))/parts
    # The rate at .10 also holds at all larger radii.
    right = length*sum(lower(j*length/parts) for j in range(parts))/parts
    right += (low-x-length)*lower(length)
    assert left < right
    print("delta and area bounds in millionths", delta, -(-left*10**6//1), right*10**6//1)
    return small


def field():
    for p, *data in ROWS:
        d, low, high, x = map(Q, data)
        factor = area(d, low, high, x)
        inner = Q("1.3")/p+Q(1000, B) if p > 1 else Q(0)
        outer = Q("2.8")/p+Q(1000, B) if p > 1 else Q(0)
        err = d+outer
        assert err < Q(".11") and inner < Q(".007")
        assert x-inner > Q(".0079")
        assert x-2*inner-Q(".00071") > Q(".003")
        assert low/2-inner > Q(".02")
        assert Q(".003")*factor**9 > Q("1.003")
        assert Q(".02")*factor**8 > Q("1.02")
        assert Q(".5")-d-2*outer > Q(".1")
        assert Q(".031408")+d+inner < Q(".13")
        assert Q(".0163")-d-inner-4*(R+Q(2621, B)) > Q("-.09")
        seed, base, cap = (Q(".044"), Q(".65"), Q(".00035")) if p == 1 else (
            Q(".066"), Q(".76"), Q(".001"))
        assert (high+2*inner)*(1+2*err)/4 < seed
        assert Q("1.031408")+d+inner-(Q(".5")-err) <= base
        widths, E = width_series(B, seed, 4, negative_intercept=base)
        assert widths[-1] <= cap
        print("ceiling widths in millionths", [-(-z*10**6//1) for z in widths])
    levels = first_hits(B, 3, initial_gain=lambda x, b: min(x, b//2)//11)
    for level in levels:
        need, s, n = activation(B, level)
        assert Q(need, B)+Q(2, B-1) < R and 2*n < B//10
    assert (R-Q(2, B-1))/11 > Q(".000064")
    assert Q(".00071")/11 > Q(".000064")


def transfer():
    h = Q(".00048")
    assert B*h > 10000
    assert Q("5.17")*B/(B-1) < Q("5.25")
    assert 1+Q(1, 192)+Q(500, B) < Q("1.01")
    rate = (Q("1.011")*Q("5.25")/h+2000)/B
    rho, gap = 10*rate, rate+Q(3021, B)
    assert rho < Q(".0005") and gap < Q(".000064")
    assert h+Q(B, B-1)*(gap+rho)+Q(1, B) < Q(".00108")
    assert rho+Q(".00071")+Q(1, B) < Q(".002")
    assert Q("4.15")+rho+Q(1, B) < Q("4.25")
    assert Q(1, 2*192)+Q(20, B) < Q(".0054")


def launch():
    for f in (True, False):
        if f:
            err = Q(45, 2**14)+Q(80, B)
            s, beta, extra = Q(".00311"), Q(".005"), Q(".0081")
        else:
            err = Q(1, 4*192)+Q(3, 192**2)+Q(280, B)
            s = Q("2.2")/(2*192)+Q(10, B)
            beta, extra = Q(".004"), Q(".0054")
        assert s+err+beta+Q(6000, B) < extra+R+Q(".0079")
        assert Q(".407")-Q(".175") >= Q(".23")
        assert 1/(Q(".77")*Q("1.77")) > Q(".73")
        assert Q(".73")*beta/(1+Q(".73")*beta)-err > Q(".0003")
    assert Q(".407")-Q(".175")-Q(".2") > Q(".03")
    assert Q(".03")/5 > Q(".005")
    assert 4000*Q(".0003") > 1
    assert Q(".13")+Q(".002")+Q(10, B) < Q(".14")
    assert Q(".407")-Q(".35")-Q("2.5")/64 > 0
    assert Q(64, 3*2**14)+Q(225, B) < Q(".002")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    field()
    transfer()
    launch()
