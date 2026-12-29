"""Rational checks for the signed launch and the interval estimates in SignedEntrance."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_clipped_frequencies import B, K, ROWS, mass, PI
from verify_digit_profile import first_hits, width_series, activation
from verify_crossing_potential import log_bounds
from verify_harmonic_entrance import width as harmonic

T = 27
DATA = ((2000000, 11666), (1800000, 10600), (1000000, 6275),
        (500000, 3392), (100000, 833), (30000, 301), (10000, 123))
MARGIN = Q(30+3*T*T, B)


@cache
def permitted(q, j):
    return harmonic(q, j)


def passes(gap, width, upper=2*B):
    assert gap > 0
    lo, hi = 180, 20000
    while hi > lo+1:
        mid = (lo+hi)//2
        u = Q(mid, 10)
        if u*gap > log_bounds(1+upper/u)[1]:
            hi = mid
        else:
            lo = mid
    u = Q(hi, 10)
    assert u*gap > log_bounds(1+upper/u)[1]
    q, j = next((q, j) for q, j in DATA if q*u <= B)
    assert u >= log_bounds(Q(q))[1]+4
    limit = permitted(q, j)
    out = u, -(-width*u*10**6//1), limit*10**6//1
    print("u, charge and cap in millionths", *out)
    assert u*width < limit, out


def descent():
    a, g = Q(39, 50), Q(1, 16)
    # Upper parabola at g. Its maximum must be strictly smaller.
    slope = a*a*(1-2*g)/(1+2*g)+2*a*a-2*a
    assert slope > 0
    top = (1-a)**2/2+a*a*g/(1+2*g)+slope**2*(g+Q(1, 2))/(4*a*a)
    assert top < g
    # t/(1+t)-3t/4 <= .018 follows by a quadratic on t >= 0.
    assert (Q(1, 4)-Q(".018"))**2 < 3*Q(".018")
    assert Q(1, 6)-Q(1, 16) > Q(".104")


def word_budget():
    for p, s, val, margin in [(4000, 12, 71, 37), (5500, 13, 66, 35),
                               (12000, 15, 55, 28)]:
        t = Q(1, s)
        x, y, z = Q(1), Q(0), Q(0)
        for _ in range(T):
            x, y, z = x+y*t+z*t*t, x, y+z
        assert (x+y+z)**1000 < Q(B, p)**1000*t**(T*val)
        a = Q(val, 1000)
        assert a-a/(2+2*a) > Q(margin, 1000)
    assert Q(9, 8)**(100*T) < Q(B, 12000)**100*Q(1, 8)**(9*T)
    assert Q(".09")/2-Q(1, 255) > Q(".037")


@cache
def widths(w0, depth, slope=Q(7, 6)):
    w, E = width_series(B, w0, depth, negative_intercept=slope)
    assert E == Q(2620, B)
    return w[-1]


def direct():
    tests = first_hits(B, 5, depth=23)
    for n, cap in ((5, ".00032"), (6, ".00130")):
        for level in tests[:n-1]:
            required, _, N = activation(B, level, 1)
            assert Q(required, B)+Q(2, B-1) < Q(cap) and N < B//100
    # P lower, P upper, smoothing size, J. The first width is unrestricted.
    broad = [(448, 480, 7, 5), (480, 550, 6, 5), (550, 640, 6, 6),
             (640, 768, 5, 6), (768, 1000, 4, 6), (1000, 1400, 3, 6),
             (1400, 2000, 3, 6), (2000, 2500, 2, 6), (2500, 2800, 2, 6)]
    params = [(p, n, Q(13, 72), Q(7, 16)-1/(h*PI)-top*mass(h)/isqrt(B))
              for p, top, h, n in broad]
    assert Q(7, 16)-1/(2*PI)-3550*mass(2)/isqrt(B) > Q(".047")
    assert Q(7, 16)-1/(2*PI)-3200*mass(2)/isqrt(B) > Q(".070")
    # Narrow intervals, with the lower margin from the period or the first width.
    params.extend((p, 5, Q(".045"), Q(m)) for p, m in (
        (2800, ".047"), (3550, ".037"), (4000, ".035"),
        (5500, ".028"), (12000, Q(1, 54))))
    params.extend([(2800, 5, Q(".08"), Q(".070")),
                   (3200, 5, Q(".08"), Q(".045")),
                   (2800, 5, Q(".118"), Q(".062")),
                   (2800, 6, Q(13, 72), Q(".100"))])
    gamma = Q(B, B-1)
    for p, n, seed, m in params:
        r = Q(".00032" if n == 5 else ".00130")
        eta = (Q(n, 2)+Q(".90"))/p+Q(600, B)
        g = Q(1, 4*p)+Q(3, p*p)+Q(433, B)
        w = widths(seed, n)
        assert n*(r+Q(2621, B)) < m
        assert Q(1, 16)+(n-1)*(r+Q(2621, B)) < Q(".11")
        assert Q(1, 6)+eta+Q(10, B) < Q(".175")
        assert Q(".11")+r+eta+Q(20, B) < Q(".13")
        assert (n+Q("1.2"))*gamma/(2*p)+Q(10, B)+gamma*(g+Q(108, B)) < eta
        assert g < Q(".001") < Q(".02") and w+Q(4, B) < Q(".01")
        assert Q(".96")-Q(".11")-gamma*Q(".02") > Q(".75")
        assert Q(".02")*2*T < 2 and 2*B < B**(n-1)
        gap = m-n*(r+Q(2621, B))-eta-Q(".80")/p-Q(128, B)
        print("direct", p, n, seed, end=" ")
        passes(gap, w+r+2*eta+MARGIN)


def motion(k, r, extra, h, speed, allowance):
    # One of the two period regimes.
    n = k+2
    for level in first_hits(B, 3, depth=23,
                            initial_gain=lambda x, b: min(x, b//2)//n):
        need, _, t = activation(B, level)
        assert Q(need, B)+Q(2, B-1) < r and 2*t < B//10
    assert B*h >= 10000 and allowance*1250/1249 < allowance+Q(".001")
    rate = ((allowance+Q(".001"))*speed/h+800)/B
    delay, g = k*rate, rate+Q(1221, B)
    assert h+Q(B, B-1)*(delay+g)+Q(1, B) < extra
    assert g < Q(".001") and delay < Q(".003")
    assert Q(11, B)*delay < 1
    assert 18*18+19*allowance < 400


def sign(d, lo, hi, k, ec, eg, w0, intercept, ceiling):
    x, y = Q(".581")-2*d, Q(".582")+2*d
    assert x-log_bounds(1+x)[1] > lo
    assert y-log_bounds(1+y)[0] < hi
    assert Q(".082")+d+Q(".1") < Q(".5")-d
    assert Q(".5")-d-2*eg > Q(1, k)
    factor = 1+(1-2*d)/y
    assert 1/(factor**k-1)+1/(factor**(k-1)-1)+2*ec < lo
    assert 1/(factor**(k-1)-1) < Q(".1")
    assert Q(".031408")+d+ec < Q(".151")
    assert hi+2*ec < Q(".5")
    assert (hi+2*ec)*(1+2*d+2*eg)/4 < w0
    assert Q(".531408")+2*d+ec+eg < intercept
    assert widths(w0, 4, intercept) < ceiling
    assert Q(".0163")-d-ec-4*(Q(".00031")+Q(2621, B)) > Q("-.11")


def graph():
    # Fast line at P < 24, using the triangle of length floor(b/55).
    assert Q(".001")+Q("2.5")*56/isqrt(B)+Q("1.002")/55*Q(".58")+(Q("1.002")/55)**2 < Q(".030")
    E = Q(1, 165)+Q(36, B)
    assert E/(1-E) < Q(".007")
    assert Q(1, T)-Q(1, B-2) > Q(".03")
    assert Q(".5")-Q(".018") > Q(".45")
    assert Q(".5")-Q(".028") > Q(".40")
    # At P >= 24 through 64, the same full-period inequality as in DriftPenalty.
    assert Q(".501")*Q(".60")+Q(".501")**2/24 < Q(".34")
    assert Q(".5")-Q(".034")-Q(".34")/24 > Q(".40")
    assert (Q(1, 4)+Q(36*128, B))/(1-Q(1, 4*24)-Q(36, B)) < Q(".26")


def long():
    graph()
    sign(Q(".028"), Q(".103"), Q(".145"), 4, 0, 0,
         Q(".039"), Q(".59"), Q(".00022"))
    assert Q("4.031408")+2*Q(".028")+Q(".50") < Q("4.60")
    motion(4, Q(".00021"), Q(".00128"), Q(".00060"), Q("4.63"), Q("1.01"))
    for p, high, _, md, cap in ROWS[:7]:
        d = Q(md, 1000)
        loss = Q(".037") if p < 24 else Q(".60")/p+Q(64, B)
        for lower, upper in ((B, 9*B//8), (9*B//8, 2*B)):
            eta = 1/(K*PI)+Q(cap, 10*isqrt(lower))+Q(260, lower)+Q(".00128")
            gap = Q(".5163")-2*d-loss-eta-4*Q(".00021")-Q(10514, B)
            width = Q(".00043")+2*eta+MARGIN
            print("spectral", p, lower, end=" ")
            passes(gap, width, upper)


def middle():
    motion(8, Q(".00031"), Q(".00182"), Q(".00085"), Q("5.2"), Q("1.022"))
    for p, high, h, d, e, x, y, low, top, seed, half, ceiling in [
        (48, 64, 27, ".034", ".01045", ".0017", ".0017", ".098", ".150", ".042", ".61", ".00027"),
        (64, 128, 17, ".053", ".00785", ".0045", ".0045", ".086", ".166", ".05", ".65", ".00045"),
        (128, 192, 13, ".068", ".00395", ".0097", ".022", ".076", ".177", ".059", ".71", ".00065"),
        (192, 256, 11, ".081", ".00265", ".0065", ".015", ".069", ".188", ".061", ".72", ".00075"),
        (256, 320, 9, ".093", ".00200", ".0049", ".011", ".062", ".199", ".064", ".74", ".00085"),
        (320, 448, 7, ".115", ".00160", ".0039", ".009", ".050", ".218", ".071", ".78", ".00115")
    ]:
        d, e, x, y, low, top, seed, half, ceiling = map(
            Q, (d, e, x, y, low, top, seed, half, ceiling))
        assert 1/(h*PI)+high*mass(h)/isqrt(B) < d
        assert Q(1, 2*p)+Q(20, B) < e and 1+Q(1, p)+Q(500, B) < Q("1.022")
        if p < 128:
            charge = Q(next(row[4] for row in ROWS if row[0] == p), 10)
            assert 1/(K*PI)+charge/isqrt(B)+Q(260, B) < e+x
        else:
            for err, H in ((x, Q("2.9")), (y, Q(6))):
                assert H/(2*p)+Q(1, 4*p)+Q(3, p*p)+Q(600, B) < e+err
            assert Q("1.27")+x+Q("1.5")+d < Q("2.9")
            assert Q("4.26")+y+Q("1.5")+d < 6
        sign(d, low, top, 8, x, y, seed, half, ceiling)
        eta = e+Q(".00182")
        loss = Q(".60" if p < 320 else ".80")/p+Q(64, B)
        gap = Q(".5163")-2*d-x-loss-eta-4*Q(".00031")-Q(10514, B)
        width = ceiling+Q(".00031")+2*eta+MARGIN
        print("matched", p, end=" ")
        passes(gap, width)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert 16*B**3+1 < 4*B**4 and 705*B < B**5//4
    descent()
    word_budget()
    direct()
    long()
    middle()
