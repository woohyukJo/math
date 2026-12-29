"""All interval budgets for LayeredComparison from 2**30 up to 2**34."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_centered_average import MEAN, PI, K
from verify_digit_profile import activation, first_hits, width_series
from verify_layered_profile import B, RADIUS

errors = {limit: Q(d, 1000) for limit, h, d in MEAN}


def weight(t, gap, width, u):
    assert gap > 0
    assert (1+gap*u/8192)**8192 > 1+Q(2**t, u), (t, float(gap), u)
    assert u >= 40 and width < Q(".02") and u*width < Q(".69"), (float(width*u), u)
    return -(-u*width*10**6//1)


def graph():
    assert (1-Q(".69")/4096)**(-4096)+Q(".001") < 2
    assert (1+Q(39, 4096))**4096 > 1000
    assert Q(".001")+Q("2.5")*261/isqrt(B)+Q(5*B, 260*(B-1)) < Q(".0405")
    assert Q(1, 780)+Q(50, B) < Q(".0015")
    assert Q(1, 6)+Q(".00692")+Q(20, B) < Q(".174")
    assert 16*B**3+1 < 4*B**4 and 705*B < B**5//4
    assert Q(".00060")+Q(4, B) < Q(".01")


def words():
    # x, y, z record no trailing zero, one, or at least two.
    t = Q(1, 15)
    x, y, z = Q(1), Q(0), Q(0)
    for n in range(1, 35):
        x, y, z = x+y*t+z*t*t, x, y+z
        if n < 30:
            continue
        count = 2**(n-16)
        assert (x+y+z)**1000 < count**1000*t**(59*n)
        assert (1+t)**(100*n) < count**100*t**(9*n)
    a = Q(".059")
    assert a-a/(2+2*a) > Q(".03")
    assert Q(".09")/2-Q(1, 255) > Q(".03")


def long_cycles():
    intervals = [
        # Lower P, upper P, spectral or sliding eta_2 in millionths,
        # exponents below and above 2**31. The first three upper rows use .005.
        (1, 128, 6300, 43, 47),
        (128, 256, 5910, 45, 50),
        (256, 576, 5720, 50, 55),
        (576, 640, 5520, 48, 53),
        (640, 768, 4970, 50, 55),
        (768, 1200, 4150, 56, 62),
    ]
    last = 1
    for p, high, num, u0, u1 in intervals:
        assert p == last
        last = high
        delta = errors[high]
        assert delta <= Q(".09")
        w = Q(".0004") if delta <= Q(".061") else Q(".0006")
        for l, t, u in [(30, 31, u0), (31, 34, u1)]:
            b = 2**l
            e = Q(num, 10**6)
            if p < 576:
                if l == 31:
                    e = Q(".005")
                C = {1: 152, 128: 139, 256: 133}[p]
                assert 1/(K*PI)+Q(C, isqrt(b))+Q(100, b) < e
                assert e >= (Q(".00572") if l == 30 else Q(".00500"))
            else:
                assert Q("5.84")/(2*p)+Q(1, 4*p)+Q(3, p*p)+Q(600, B) < e
            eta = e+(Q(".00062") if l == 30 else Q(".00046"))
            graph_loss = min(Q(".042"), Q(9, p)+Q(1280, B))
            gap = (Q(".5163")-2*delta-graph_loss-eta-4*RADIUS
                   -Q(4*2621+30, B))
            width = w+RADIUS+2*eta+Q(30+3*t*t, B)
            assert eta <= Q(".00692")
            print("profile above rotation", p, l, u, weight(t, gap, width, u))
    assert last == 1200


def short_cycles():
    tests = first_hits(B)
    rows = [
        (1200, 1500, 6, 78),
        (1500, 2000, 6, 84),
        (2000, 3000, 6, 96),
        (3000, 5000, 6, 130),
        (5000, 8000, 6, 215),
        (8000, 10000, 6, 365),
        (10000, 32768, 5, 620),
        (32768, None, 5, 1200),
        (10000, None, 6, 480),
    ]
    for p, high, j, u in rows:
        if p < 10000:
            margin = Q(".375")-errors[high]
        elif j == 6:
            margin = Q(".04")
        else:
            margin = Q(".03") if high else Q(1, 68)
        r = max(Q(".9")/p+Q(".00002"), Q(".00024") if j == 6 else Q(".00006"))
        for level in tests[:j-1]:
            needed, s, n = activation(B, level)
            assert Q(needed-1, B)+Q(2, B-1) < r and 2*n < B//10
        widths, E = width_series(B, Q(13, 72) if j == 6 else Q(".04"), j)
        assert j*(r+E+Q(1, B)) < margin and (j-1)*(r+E+Q(1, B)) < Q(".005")
        gamma = Q(B, B-1)
        eta = Q("4.06")/p+Q(600, B)
        g = Q(1, 4*p)+Q(3, p*p)+Q(433, B)
        assert Q("7.2")*gamma/(2*p)+Q(10, B)+gamma*(g+Q(108, B)) < eta
        assert r < Q(".001") and g < Q(".001")
        rm = r-Q(2, B-1)
        assert g < rm/(2+rm)
        bottom = Q(1, 4*p)+Q(200, B)
        beta = r+Q("1.3")/p
        assert beta < Q(".003") and bottom < beta/(2+beta)/4
        assert beta-r+Q("2.17")/p+2*bottom+Q(100, B) < eta
        assert Q(".13")+widths[-1]+r+eta+Q(20, B) < Q(".14")
        assert Q(1, 6)+eta+Q(10, B) < Q(".171")
        assert widths[-1]+Q(4, B) < Q(".01") and 16*B**3+1 < 4*B**(j-1)
        assert (100*(j+1)+5)*B < B**j//4
        gap = margin-j*(r+E+Q(1, B))-eta-Q(9, p)-Q(1300, B)
        width = widths[-1]+r+2*eta+Q(30+3*34**2, B)
        print("direct profile", p, j, u, weight(34, gap, width, u))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    graph()
    words()
    long_cycles()
    short_cycles()
