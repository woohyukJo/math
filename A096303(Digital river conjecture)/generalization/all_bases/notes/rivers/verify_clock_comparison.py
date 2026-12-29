"""All period intervals for ClockComparison on 2**28 <= b < 2**30."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_clock_average import MEANS, B
from verify_crossing_times import CASES
from verify_digit_profile import first_hits, activation, width_series

ERRORS = {p: Q(d, 1000) for p, h, d in MEANS}


def weight(t, b, margin, width, u):
    assert margin > 0 and u >= 18
    assert (1+margin*u/16384)**16384 > 1+Q(2**t, u), (float(margin), u)
    cap = max(Q(j, 100) for q, j, *rest in CASES if q*u <= b)
    assert u*width <= cap, (u, float(u*width), cap)
    return -(-u*width*10**6//1), cap


def word_counts():
    a = Q(1, 13)
    x, y, z = Q(1), Q(0), Q(0)
    for n in range(1, 31):
        x, y, z = x+y*a+z*a*a, x, y+z
        if n >= 28:
            for p, d in [(13, 66), (14, 57)]:
                count = 2**(n-1-p)
                assert (x+y+z)**1000 < count**1000*a**(n*d)
            assert (1+Q(1, 8))**(100*n) < (2**(n-14))**100*Q(1, 8)**(11*n)
            assert (1+Q(1, 8))**(100*n) < (2**(n-15))**100*Q(1, 8)**(9*n)
    for d, margin in [(".066", ".035"), (".057", ".03")]:
        d = Q(d)
        assert d-d/(2+2*d) > Q(margin)
    assert Q(3, 2)*Q(5, 3) < Q(3, 2)+2*(1-Q(5, 18))**2
    assert Q(9, 16) > Q(5, 18)
    assert Q(1, 8)-Q(5, 216) < Q(".102")
    assert Q(1, 6)-Q(".102") > Q(".05")
    for j in range(5, 9):
        assert Q(1, j)-Q(1, 2**(j-1)-1)-Q(1, 2*(j+1)) >= Q(".05")
    assert Q(".11")/2-Q(1, 255) > Q(".05")
    assert Q(".09")/2-Q(1, 255) > Q(".03")


def short():
    rows = [
        # Lower endpoint, upper endpoint, width assumption or zero, margin, u
        (640, 768, 0, ".293", 61),
        (768, 1024, 0, ".273", 67),
        (1024, 1500, 0, ".240", 75),
        (1500, 2000, 0, ".210", 84),
        (2000, 3000, 0, ".159", 110),
        (3000, 4000, 0, ".114", 150),
        (4000, 4750, 0, ".084", 205),
        (4750, 5500, 0, ".060", 285),
        (5500, 8192, 5, ".035", 450),
        (8192, 16384, 5, ".030", 520),
        (16384, None, 5, Q(1, 60), 920),
        (5500, 8192, 6, ".050", 337),
        (8192, None, 6, ".041", 412)
    ]
    levels = first_hits(B)
    for p, end, mode, om, u in rows:
        omega = Q(om)
        if not mode:
            assert Q(".398")-ERRORS[end] >= omega
        j = 5 if mode == 5 else 6
        r = max(Q(".9")/p+Q(".00002"), Q(".00070") if j == 6 else Q(".00017"))
        eta = Q("4.06")/p+Q(600, B)
        g = Q(1, 4*p)+Q(3, p*p)+Q(433, B)
        widths, E = width_series(B, Q(".05") if j == 5 else Q(13, 72), j)
        for level in levels[:j-1]:
            need, s, n = activation(B, level)
            assert Q(need, B)+Q(2, B-1) < r and 2*n < B//10
        assert j*(r+E+Q(1, B)) < omega
        assert Q(".102")+(j-1)*(r+E+Q(1, B)) < Q(".11")
        assert Q(".11")+r+eta+Q(20, B) < Q(".13")
        assert Q(1, 6)+eta+Q(10, B) < Q(".174")
        gamma = Q(B, B-1)
        assert Q("7.2")*gamma/(2*p)+Q(10, B)+gamma*(g+Q(108, B)) < eta
        rm = r-Q(2, B-1)
        assert g < Q(".001") and g < rm/(2+rm)
        beta = r+(Q(".95") if p == 640 else Q("1.3"))/p
        bottom = Q(1, 4*p)+Q(200, B)
        assert beta < Q(".003")
        if p == 640:
            assert Q(".5")-ERRORS[768]-Q(1, 6)-Q(1, 5) > Q(".025")
            assert min(Q(".025")/5, beta/(2+beta)) > 2*bottom+Q(100, B)
        else:
            assert bottom < beta/(2+beta)/4
        assert beta-r+Q("2.17")/p+2*bottom+Q(100, B) < eta
        gap = omega-j*(r+E+Q(1, B))-eta-Q(".8")/p-Q(100, B)
        width = widths[-1]+r+2*eta+Q(30+3*30**2, B)
        print("direct", p, j, u, *weight(30, B, gap, width, u))


def longer():
    params = [
        (1, 32, 10050, 37, 39),
        (32, 64, 9730, 38, 39),
        (64, 128, 9500, 39, 41),
        (128, 192, 9180, 41, 43),
        (192, 320, 5400, 45, 47),
        (320, 512, 5400, 51, 53),
        (512, 640, 5400, 54, 56)
    ]
    last = 1
    for p, end, allowed, u0, u1 in params:
        assert p == last
        last = end
        d = ERRORS[end]
        ec = Q("1.3")/p+Q(1000, B) if p >= 192 else Q(0)
        w = Q(".001") if p >= 192 else Q(".00035")
        graph = Q(".026") if p == 1 else Q(".60")/p+Q(64, B)
        assert Q(".5")-d >= (Q(".45") if p == 1 else Q(".4"))
        for b, t, u in [(B, 29, u0), (2*B, 30, u1)]:
            eta2 = Q(allowed, 10**6) if b == B or p >= 192 else Q(".0081")
            extra = Q(".00108")
            eta = eta2+extra
            r = Q(".00071")
            gap = Q(".5163")-2*d-ec-graph-eta-4*r-Q(4*2621+30, B)
            width = w+r+2*eta+Q(30+3*t*t, B)
            assert Q(".13")+eta+Q(10, B) < Q(".174")
            assert Q(".09")+eta+r+Q(20, B) < Q(".13")
            print("layered", p, t, u, *weight(t, b, gap, width, u))
    assert last == 640


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert B-1 > 60*30**2 and Q(3, 2)*28+22 < 3*28
    assert 16*B**3+1 < 4*B**4 and 705*B < B**5//4
    assert Q(".001")+Q(4, B) < Q(".01")
    word_counts()
    short()
    longer()
