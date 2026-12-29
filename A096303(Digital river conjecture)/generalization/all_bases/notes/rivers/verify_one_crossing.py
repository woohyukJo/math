"""The one-hit argument and the interval ledger in OneCrossing."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_seam_variation import mass, MEANS, PI, B
from verify_return_separation import area
from verify_digit_profile import first_hits, width_series, activation
from verify_crossing_times import CASES

T = 28
EXTRA = ((1500, 4, 195), (2000, 3, 232), (3000, 3, 294), (3700, 2, 330))
ERRORS = {p: Q(d, 1000) for p, h, d in (*MEANS, *EXTRA)}


def weight(u, margin, width):
    assert margin > 0 and u >= 18
    value = term = Q(1)
    for k in range(1, 81):
        term *= margin*u/k
        value += term
    assert value > 1+Q(2**T, u), (u, float(margin))
    cap = max(Q(j, 100) for q, j, *rest in CASES if q*u <= B)
    assert u*width <= cap, (u, float(u*width), cap)
    return -(-u*width*10**6//1), cap


def graph():
    assert Q(".001")+Q("2.5")*66/isqrt(B)+Q("1.002")/65*Q(".576")+(Q("1.002")/65)**2 < Q(".026")
    assert Q(1, 28)-Q(1, B-2) > Q(".03")
    E = Q(1, 195)+Q(36, B)
    assert E/(1-E) < Q(".006")
    for p, h, d in EXTRA:
        assert 1/(h*PI)+p*mass(h)/isqrt(B) < Q(d, 1000)


def word_budget():
    for p, s, val, margin in [(5500, 12, 72, 38), (16384, 15, 57, 30)]:
        x, y, z = Q(1), Q(0), Q(0)
        t = Q(1, s)
        for _ in range(T):
            x, y, z = x+y*t+z*t*t, x, y+z
        assert (x+y+z)**1000 < Q(B, p)**1000*t**(T*val)
        d = Q(val, 1000)
        assert d-d/(2+2*d) > Q(margin, 1000)
    assert Q(9, 8)**(100*T) < Q(B, 16384)**100*Q(1, 8)**(9*T)
    assert Q(".09")/2-Q(1, 255) > Q(".038")
    assert Q(1, 6)-Q(".102") > Q(".06")
    assert Q(1, 6)-Q(1, 31)-Q(1, 14) > Q(".06")
    assert Q(1, 5)-Q(1, 20)-Q(1, 12) > Q(".06")
    assert Q(1, 4)-Q(1, 15)-Q(1, 10) > Q(".06")
    assert 31*Q(1, 20)-1 > Q(1, 2)


def direct():
    rows = [
        (640, 768, 0, ".268", 62),
        (768, 1024, 0, ".243", 68),
        (1024, 1500, 0, ".203", 80),
        (1500, 2000, 0, ".166", 97),
        (2000, 3000, 0, ".104", 151),
        (3000, 3700, 0, ".068", 228),
        (3700, 5500, 5, ".038", 385),
        (5500, 16384, 5, ".030", 490),
        (16384, None, 5, Q(1, 56), 790),
        (3700, None, 6, ".060", 260)
    ]
    tests = first_hits(B)
    for p, end, mode, m, u in rows:
        j = 5 if mode == 5 else 6
        margin = Q(m)
        if not mode:
            assert Q(".398")-ERRORS[end] >= margin
        r = max(Q(".70")/p+Q(".00001"), Q(".00077") if j == 6 else Q(".00019"))
        eta = (Q("3.90") if j == 6 else Q("3.40"))/p+Q(600, B)
        g = Q(1, 4*p)+Q(3, p*p)+Q(433, B)
        w, E = width_series(B, Q(13, 72) if j == 6 else Q(".06"), j)
        for level in tests[:j-1]:
            needed, s, n = activation(B, level, 1)
            assert Q(needed, B)+Q(2, B-1) < r and n < B//100
        assert j*(r+E+Q(1, B)) < margin and (j-1)*(r+E+Q(1, B)) < Q(".008")
        assert Q(".102")+Q(".008") == Q(".11")
        assert Q(1, 6)+eta+Q(10, B) < Q(".174")
        assert Q(".11")+r+eta+Q(20, B) < Q(".13")
        gamma = Q(B, B-1)
        assert (j+Q("1.2"))*gamma/(2*p)+Q(10, B)+gamma*(g+Q(108, B)) < eta
        rm = r-Q(2, B-1)
        assert g < Q(".001") and g < rm/(2+rm)
        assert w[-1]+Q(4, B) < Q(".01")
        assert Q(".96")-Q(".11")-gamma*Q(".02") > Q(".75")
        assert Q(".02")*2*T < 2 and 2*B < B**(j-1)
        beta = r+Q("1.42")/p
        bottom = Q(1, 4*p)+Q(3, p*p)+Q(200, B)
        assert beta < Q(".004") and bottom < beta/(2+beta)/4
        assert beta-r+Q("1.1")/p+2*bottom+Q(100, B) < eta
        gap = margin-j*(r+E+Q(1, B))-eta-Q(".8")/p-Q(100, B)
        width = w[-1]+r+2*eta+Q(30+3*T*T, B)
        print("direct", p, j, *weight(Q(u), gap, width))


def rates():
    # lower P, error, first width range, separation, two location errors,
    # width seed and intercept, final profile cap
    rows = [(1, ".027", ".103", ".144", ".020", 0, 0, ".038", ".59", ".00020"),
            (64, ".055", ".085", ".167", ".016", ".0026", ".0026", ".049", ".65", ".00040"),
            (192, ".075", ".072", ".183", ".013", ".0042", ".0122", ".060", ".72", ".00075"),
            (320, ".093", ".062", ".199", ".011", ".0014", ".0062", ".061", ".75", ".00080"),
            (448, ".116", ".049", ".219", ".008", 0, ".0035", ".069", ".78", ".00110")]
    for p, *values in rows:
        d, lo, hi, x, ec, eg, seed, a, cap = map(Q, values)
        factor = area(d, lo, hi, x)
        assert x-ec >= Q(".008")
        assert Q(".031408")+d+ec < Q(".149")
        assert Q(".5")-d-2*eg > Q(".2")
        assert (hi+2*ec)*(1+2*d+2*eg)/4 < seed
        assert Q(".531408")+2*d+ec+eg < a
        w, E = width_series(B, seed, 4, negative_intercept=a)
        assert w[-1] < cap
        if p == 1:
            assert Q(".018")*factor**5 > Q("1.018")
            assert Q(".05")*factor**4 > Q("1.05")
            assert x-Q(".00047") > Q(".018") and lo/2 > Q(".05")
        else:
            assert x-2*ec-Q(".00090") > Q(".003")
            assert lo/2-ec > Q(".02")
            assert Q(".003")*factor**9 > Q("1.003")
            assert Q(".02")*factor**8 > Q("1.02")
        r = Q(".00047") if p == 1 else Q(".00090")
        assert Q(".0163")-d-ec-4*(r+E+Q(1, B)) > Q("-.11")
        print("width", p, -(-w[-1]*10**6//1))


def motion():
    assert Q(".031408")+Q(".116")+Q(".0009")+Q(".00001") < Q(".15")
    assert Q("5.17")*B/(B-1) < Q("5.2")
    assert 18*18+19*Q("1.02") < 400
    for n, k, fee, h, r, add in [
        (5, 5, "1.01", ".00052", ".00047", ".00104"),
        (11, 10, "1.02", ".00065", ".00090", ".00142")
    ]:
        fee, h, r, add = map(Q, (fee, h, r, add))
        assert h*B >= 10000
        assert fee*1250/1249 < fee+Q(".001")
        R = ((fee+Q(".001"))*Q("5.2")/h+800)/B
        delay = k*R
        g = R+Q(1221, B)
        assert delay+Q(".00090")+Q(1, B) < Q(".002")
        assert h+Q(B, B-1)*(delay+g)+Q(1, B) < add
        assert g < (r-Q(2, B-1))/n and g < Q(".00090")/n
        for level in first_hits(B, 3, initial_gain=lambda x, b: min(x, b//2)//n):
            need, s, t = activation(B, level)
            assert Q(need, B)+Q(2, B-1) < r and 2*t < B//10


def location():
    for p, ec, eg, eta in [(64, ".0026", ".0026", ".0082"),
                           (192, ".0042", ".0122", ".0050"),
                           (320, ".0014", ".0062", ".0042"),
                           (448, 0, ".0035", ".0042")]:
        eta, ec, eg = map(Q, (eta, ec, eg))
        assert eta >= Q(1, 2*p)+Q(20, B)
        assert 1+Q(1, p)+Q(500, B) < Q("1.02")
        if p == 64:
            assert Q(".01077") <= eta+ec and Q("4.26")+ec < Q("4.27")
        else:
            assert Q("1.27")+ec+Q("1.616") <= Q("2.9")
            assert Q("4.26")+eg+Q("1.616") < 6
            for err, H in [(ec, Q("2.9")), (eg, Q(6))]:
                assert H/(2*p)+Q(1, 4*p)+Q(3, p*p)+Q(600, B) <= eta+err


def launch():
    for p, eta in [(1, ".01050"), (64, ".0082"), (192, ".0042")]:
        s = Q(".00312") if p < 192 else Q("1.1")/p+Q(10, B)
        E = Q(45, isqrt(B))+Q(80, B) if p < 192 else Q(1, 4*p)+Q(3, p*p)+Q(280, B)
        beta = Q(".0065") if p < 192 else Q(".004")
        assert s+E+beta+Q(6000, B) < Q(eta)+Q(".008")
        z = Q(".70") if p < 192 else Q(".65")
        v = Q(".30") if p < 192 else Q(".18")
        assert 1/((1-v)*(2-v)) > z
        assert z*beta/(1+z*beta)-E > Q(".0003")
        assert Q(".03")*Q(".15")-E > Q(".0003")
    assert Q(".445")-Q(".137") > Q(".30")
    assert Q(".384")-Q(".198") > Q(".18")
    assert Q(".384")-Q(".198")-Q(".15") > Q(".03")
    assert Q(".03")*Q(".15") > Q(".004")
    assert Q(".384")-Q(".35")-Q("2.5")/128 > 0
    assert Q(128, 3*isqrt(B))+Q(225, B) < Q(".004")
    assert Q(".149")+Q(".002")+Q(10, B) < Q(".16")
    assert Q(".16")+1-Q(".84")+Q(20, B) < Q(".35")


def longer():
    rows = [(1, 16, 10930, 0, 200, "35.5"),
            (16, 32, 10770, 0, 200, "36.3"),
            (32, 64, 10500, 0, 200, "36.9"),
            (64, 192, 8200, 2600, 400, "42"),
            (192, 320, 5000, 4200, 750, "46"),
            (320, 448, 4200, 1400, 800, "50"),
            (448, 640, 4200, 0, 1100, "57")]
    for p, high, eta, ec, w, u in rows:
        d = ERRORS[high]
        if p <= 16:
            loss = Q(".032")
        elif p < 448:
            loss = Q(".60")/p+Q(64, B)
        else:
            loss = Q(".80")/p+Q(64, B)
        r = Q(470 if p < 64 else 900, 10**6)
        shift = Q(eta+(1040 if p < 64 else 1420), 10**6)
        gap = Q(".5163")-2*d-Q(ec, 10**6)-loss-shift-4*r-Q(4*2621+30, B)
        width = Q(w, 10**6)+r+2*shift+Q(30+3*T*T, B)
        print("matched", p, *weight(Q(u), gap, width))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert 16*B**3+1 < 4*B**4 and 705*B < B**5//4
    graph()
    word_budget()
    direct()
    rates()
    motion()
    location()
    launch()
    longer()
