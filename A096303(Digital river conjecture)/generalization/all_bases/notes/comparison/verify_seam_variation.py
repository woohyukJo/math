"""Variation estimates and period budgets for SeamVariation."""
from fractions import Fraction as Q
from math import isqrt

from verify_clock_average import BOUNDS, K, W, L, PI, mass

B = 2**27
SMALL = Q(".5")
MEANS = [(16, 80, 11), (32, 52, 17), (64, 34, 27), (96, 26, 35),
         (128, 21, 42), (192, 16, 55), (256, 13, 65), (320, 12, 75),
         (384, 10, 84), (448, 9, 93), (512, 8, 101), (576, 8, 109),
         (640, 7, 116), (768, 6, 130), (1024, 6, 155)]
# P, discrepancy in thousandths, upper logarithm, charge and eta in millionths.
ROWS = [(1, 11, "10.12", 91, 10930), (16, 17, "7.35", 89, 10770),
        (32, 27, "6.65", 86, 10500), (64, 55, "5.96", 89, 10770)]


def check_constants():
    assert isqrt(B)//3 >= 3861
    assert Q(3*2**14*3862, 2*3861) < 24600
    assert Q(1, 9)+Q(6, 36*isqrt(B))+Q(220, isqrt(B))+2*W/3861 < Q(".2")
    assert Q(128**2*4*K*K, isqrt(B)**3)/PI+Q(12, isqrt(B)) < Q(".002")
    assert Q(10*2*K, B) < Q(".001")
    assert Q(4, isqrt(128*B)) < Q(".001")/(2*Q(22, 7))
    assert Q(1, 2)+Q(6, 128) < Q(".55")
    assert Q(128, 127) < Q("1.01")
    assert 1/(K*PI)+Q(2, 3*isqrt(B))+Q(10, B) < Q(".00312")
    for p, h, bound in MEANS:
        assert 1/(h*PI)+p*mass(h)/isqrt(B) < Q(bound, 1000)
    # A single inverse-time reference.
    var = Q("1.001")*Q("33.4")/(2*PI*Q("1.5"))+Q(".001")
    assert Q("1.5")*12+Q(".002")+22+Q("1.12")*var < 45


def branch_bounds(a, b, d):
    values = []
    if a <= -SMALL-d:
        u = min(b, -SMALL-d)
        W0 = Q("1.5")-a+d
        l = min(1, -u-SMALL+d)
        v = 1+2*d-2*a-l*(-u-d)/W0
        e = Q("1.25")+4*d+Q(3, 8)*l/W0
        j = 1+4*d
        if b <= -Q("1.5")-d:
            v = 2*(1-a+d)/(1+SMALL/W0)-1
            e = 1+2*d+Q(".25")*(1+1/W0)/(1+SMALL/W0)
            j = Q(1)
        values.append((v, e, j))
    if b >= -SMALL-d and a <= SMALL+d:
        values.append((2+4*d, Q("2.25")+4*d, 1+4*d))
    if b >= SMALL-d:
        M = b+SMALL+d
        v = 1+2*(b+d)/(1+SMALL/M)
        e = 2+2*d+Q(".25")*(1+1/M)/(1+SMALL/M)
        if a > Q("1.5")+d:
            e -= 1
        values.append((v, e, Q(1)))
    return tuple(map(max, zip(*values)))


def directed(a, b, d):
    if not (a > Q("1.05")+d or b < -Q("1.5")-d):
        return None
    m = a-SMALL-d if a > 0 else -b-Q("1.5")-d
    l = b+1+d if a > 0 else -a+1+d
    j = Q("4.125") if a > 0 else Q("1.125")
    step = 1/(m*(m+1))
    if 2*d*l*step >= 1:
        return None
    return (1+2*d*(1/m+j*step))/(1-2*d*l*step)


def arc(a, b, d, table, fixed):
    H = max(abs(a+SMALL), abs(b+SMALL))+1+d
    assert H <= 6
    v, e, j = branch_bounds(a, b, d)
    q = directed(a, b, d)
    choices = []
    for t, index in ((Q("1.25"), 0), (Q("1.5"), 2)):
        A1, A2 = Q(table[index], 10), Q(table[index+1], 10)
        charges = [(Q(2), 2*v+e+j)]
        if q is not None and q < 2:
            charges.append((q, q*(v+j)+e+j))
        for fee, m in charges:
            # Propose a nearby cutoff using the square root rounded down.
            s = Q("1.001")*A2*m/(2*PI*fee*A1)
            c = max(Q(1), H/t, Q(isqrt(s*10**6//1), 1000))
            if c > 4:
                continue
            gamma = Q("1.001")*A2/(2*PI*c)+Q(".001")
            z = (fee*(c*A1+Q(".002"))+gamma*m+fixed+t*L/PI+H/3)
            choices.append(z)
    return min(choices)


def check_charges():
    for p, num, hi, bound, eta in ROWS:
        table = BOUNDS[max(i for i in BOUNDS if i <= p)]
        d, hi = Q(num, 1000), Q(hi)
        N = -(-24600//p)
        assert N >= 128 and (1+hi/65536)**65536 > N
        fixed = (Q("6.01")+2*hi)*W/PI+Q(".2")
        z, i = max((arc(Q(i, 100), Q(i+1, 100), d, table, fixed), i)
                   for i in range(-427, 427))
        print("P, arc, charge ceiling", p, i, -(-z*100//1))
        assert z < bound
        assert 1/(K*PI)+Q(bound, isqrt(B))+Q(260, B) < Q(eta, 10**6)
        assert Q(bound, isqrt(B))+Q(250, B) < Q(".01")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_constants()
    check_charges()
