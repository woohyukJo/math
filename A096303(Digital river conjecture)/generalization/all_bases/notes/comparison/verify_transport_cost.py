"""Finite algebra and cost budgets in TransportCost. No orbit enumeration."""
from fractions import Fraction as Q
from random import Random


def signed(x, b, j):
    result = 0
    for _ in range(j):
        x, digit = divmod(x, b)
        result += digit
    return result + x


def identities():
    rng = Random(271828)
    for _ in range(10000):
        b, j = rng.randrange(3, 1000), rng.randrange(3, 13)
        D = b-1
        delta = rng.randrange(-10*b, 10*b)
        i = rng.randrange(b**(j+3))
        x = rng.randrange(-b**(j+3), b**(j+3))
        w = x + D*rng.randrange(-8, 9)
        Q0 = (i//b**(j-1))*b + rng.randrange(i//b**(j-2) % b + 1)
        J = rng.randrange(-b**4, b**4)
        n, m = i//b**(j-1), w//b**j
        t, X = Q(i, b**(j-1)), Q(x, b**j)
        for sign in (-1, 0, 1):
            mm = m+sign
            new = delta-J+Q0+D*(mm-n)
            t1, X1 = b*t-Q0, b*X-J
            assert (new+t1-X1)/D == (delta+t-X)/D + t-n-X+mm
            i1, x1, w1 = i-Q0*b**(j-2), x-J*b**(j-1), w-J*b**(j-1)
            assert (x1-i1-new) % D == (x-i-delta) % D
            old = signed(w, b, j)-delta-signed(i, b, j-1)
            translated = signed(w1, b, j-1)-new-signed(i1, b, j-2)
            assert translated == old-D*sign
        # The scale-two floor, including arbitrary negative signed heights.
        d = (x-i-delta) % D
        k = (x-i-delta-d)//D
        t, X = Q(i, b), Q(x, b*b)
        H = (delta+t-X)/D
        assert Q(i+delta-k+d, b) == t-X+H+Q(d, D)
        new = x+signed(x, b, 2)+1-delta-signed(i, b, 1)
        k1 = (new-(i+1)-delta-(2*d % D))//D
        assert k1-k == (2*d//D - ((t % 1-X+H+Q(d, D))//1) - x//(b*b))


def budgets():
    # Omitted blocks and the maximum number of remaining runs.
    assert 22*30+23*Q("1.001") < 1000
    assert Q("1.001")*1250/1249 < Q("1.002")
    assert 4*30+3*Q("1.001") < 150
    assert 12+4+60 < 200
    V = Q("6.25")
    assert V+(3*V+Q("1.01"))/4 < 12
    assert 200*(3*V+Q("1.01"))+20 < 20000
    B = 2**40
    E = Q(1, 4*2**14)+Q(200, B)
    assert (2*V+Q("1.01"))*E+Q(20, B) < Q(".001")
    assert V*E < Q(".0004")
    # The use of the arbitrarily long middle group.
    for h in range(2, 11):
        for lo, hi in ((0, 0), (0, 1), (0, 8), (3, 7), (7, 8)):
            values = sorted([0, 1, 3, 4, 6, 7, 8]+[lo]*30+[hi]*30)
            v = [x for x in values for _ in range(h)]
            groups = 0
            for part in ([x for x in v if x <= lo],
                         [x for x in v if x >= hi and x > lo]):
                i = 0
                while i < len(part):
                    groups += 1
                    cap = part[i]+h
                    while i < len(part) and part[i] <= cap:
                        i += 1
            groups += int(any(lo < x < hi for x in v))
            assert groups <= 3+Q(lo+8-hi, h)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    identities()
    budgets()
    print("signed translations, exact bottom floor, group bounds and tolerances passed")
