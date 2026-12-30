"""Rational endpoint checks in MiddleDepth, no moduli or phase lists."""
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_digit_profile import first_hits, activation
from verify_interval_band import launch, logq

B = 2**23
END = 2**27
N = 1700
PI = Q("3.14159")
MATCHED = 163840, Q(".966")
DIRECT = 16384, Q(".938")


def deviation(b, p):
    root = isqrt(b)
    return Q(2*p, b) + Q(p, root)*(logq(Q(root, p))[1]+Q("1.82"))/PI


def velocity():
    # CyclicPrefix, using a maximum representative word length of 27.
    r = 27
    c2 = 2*(r+1) + comb(r, 2)
    c3 = 3*(r+1) + 2*comb(r, 2) + comb(r, 3)
    zeros = 3 + 2*r + comb(r, 2)
    assert (c2, c3, zeros) == (407, 3711, 408)
    target = lambda p: Q(1, 36)+Q(84, p)
    for lo, hi, count, loss in [(1280, 2048, 3, c3), (2048, 10000, 2, c2)]:
        u = (3-Q(zeros*hi, B))/27
        assert 0 < u < Q(1, 3)
        assert target(lo) < u-8*u*u/7
        for p in (lo, hi):
            assert (count-Q(loss*p, B))/26 > target(p)
    assert target(1280) < Q(1, 8)
    assert target(10000) < Q(1, 27)-Q(1, 2**23-1)
    # Tangent to 3x/4+x^2/2 at x=.075, followed by the translate loss.
    assert Q(".825")*target(1280)-Q(".075")**2/2 < Q(".09")
    assert Q(".825")/36-Q(".075")**2/2 > Q(".020")
    assert Q(".825")*84-Q("2.42") > Q("66.85")
    assert Q(1, 27)-Q(1, 2**23-1)-Q(".03") > (Q("1.8")/1280+Q(4, B))*B/(B-1)
    M = 2+Q(".6")*END/1280
    assert 2*logq(M/6)[1] < 20
    a = Q(".6")/1280+Q(30, B)
    # E/c <= a*(1+6/b)+6/b^2. Use the denominator bound from E<.001.
    ratio = 1+Q(1, 1)/(Q(".49")*(Q(".49")*B-1)*Q(".8"))
    last = 1/(Q(".49")*B-1)**2/Q(".8")
    assert ratio < 1+Q(6, B) and last < Q(6, B**2)
    assert a*ratio+last < Q(".001")
    assert Q(".6")*ratio/Q(".999") < Q(".61")
    assert (30*ratio+B*last)/Q(".999") < 32
    assert Q("1.8")*B/(B-1)+Q(".61") < Q("2.42")
    assert Q(4*B, B-1)+32 < 40
    # Full-period reward estimate.
    r = Q(B, B-1)/40
    e = Q(1, 160)+(10+logq(Q(B))[1])/B
    assert Q(B, 4*(B-1))+40*r*r/(6*(1-r))+1/(4*(1-e)) < Q(".55")
    assert (10+logq(Q(END))[1])/(1-e) < 30


def fraction(q, sig):
    j = (isqrt(6400*q)+q)//160
    assert 5 <= j <= q//20
    h = sum(Q(1, i) for i in range(1, j+1))
    a = 1+logq(j)[0]+Q(".98")/q-Q(j, q)*(4+logq(Q(q, j))[1])
    assert sig < 1-Q(2, q)
    assert sig < (Q(".38")-Q(10, q))*(1+h)/Q("1.388")-Q(2*j, q)
    assert Q(17, 18)/Q(".036") > max(13, logq(q)[1]+4)

    def lines(mu):
        d = Q(".6615")+5*mu/8-Q("2.02")/q
        v = Q(".694")*(mu+Q(2*j, q))/(1+h)+Q("4.5")/q
        return (a+mu)/(1+h)-v, (a+mu+(h-1)*d)/(2*h)-v

    lo, hi = lines(Q(0)), lines(Q(1))
    x = lo[0]-lo[1]
    y = hi[1]-hi[0]
    assert x > 0 and y > 0
    for mu in [Q(0), x/(x+y), Q(1)]:
        e = max(lines(mu))
        assert 0 < e < 17 and 17*e > sig*(17+mu+Q(N+3, q)-e)


def profile():
    rows = first_hits(B, 3, depth=18, parts=32, initial_gain=lambda z, h: h*z//(2*h+z))
    for row, bound in zip(rows, (70, 432, 2534), strict=True):
        need, s, n = activation(B, row, 1)
        assert need+2 < bound and s > 0 and n < B//100
    assert 70+432+2*2534 == 5570
    assert Q(5570+112, B) < Q(1, 54)
    assert Q(1, 6)+Q("2.865")/256+Q(81, B) < Q(".18")
    assert (Q(5)+Q(1, 6))*B/(B-1) < Q("5.2")
    assert Q("5.201")/2+Q(1, 4)+Q("5.2")/(4*256) < Q("2.865")
    assert Q(1, 4*256)+Q("5.2")/(4*256**2)+Q(4*9+1+2*9**2, B) < Q(".05")
    assert Q(".181")/36+Q(56+20, B) < Q(".01")
    assert Q(1, 6)+Q("2.865")/256+Q(81+10, B) < Q(".179")
    assert Q(".94")-Q(".11")-Q(".05")*B/(B-1) > Q(".75")


def geometry():
    assert deviation(B, 256) < Q(".12")
    assert Q(1, 6)+Q(".1") < Q(".5")-Q(".12")
    for speed, offset, domain in [(3, "1.3", "1.26"), (5, "2.8", "3.18")]:
        assert Q(domain)+Q(offset)/40+Q(60, B)+Q("1.62") < speed
        assert Q(speed, 2)+Q(".0005")-Q(".25")+Q(speed, 160) < Q(offset)
    assert Q(".25")+Q(5, 160)+Q(12*256, B) < 1
    for p in (40, 128, 256):
        d = deviation(B, p)
        x = Q("1.3")/p+Q(60, B)
        y = Q("2.8")/p+Q(60, B)
        u, v = Q(".581")-2*d, Q(".582")+2*d
        tangent = Q(".4")-logq(Q("1.4"))[1]+2*(u-Q(".4"))/7
        l = Q("1.582")/v

        def radius(j):
            return max(1/(l**j-1), 1/((1+u)*l**(j-1)-1))

        assert radius(6) < Q(".1") and 2*x+radius(6)+radius(12) < tangent
        assert Q(".5")-d-2*y > Q(1, 6) and d+y < Q(".17")
        if p <= 128:
            assert v-logq(1+v)[0]+2*x < Q(".209")
        if p == 128:
            assert Q(".181")+2*x < Q(".209")
        assert 1+2*d+2*y < Q("1.262")
        assert Q(".031408")+d+x < Q(".157")
        assert Q(".0163")-d-x-Q(259+1471+2682+52, B) > Q("-.11")
    assert Q(".209")*Q("1.262")/4 < Q(".066")
    assert Q(".5")+Q(".157")+Q(".17") < Q(".85")
    assert Q(".157")+Q(".016")+Q(20, B) < Q(".179")
    counts = [launch(i, 6) for i in range(23, 27)]
    assert tuple(map(max, zip(*counts))) == (259, 1471, 2682)
    # Matched transfer at h=3.8/sqrt(b).
    assert 1+Q(1, 40)+Q(22, B) < Q("1.026")
    assert 18+7*Q("1.026") < 26
    assert Q("3.8")*isqrt(B) > 1400
    rate = Q("2.01")*Q("1.026")/Q("3.8")
    r = rate/isqrt(B)+Q(52, B)
    assert 6*r < Q(".018") and r+Q(3*26+21, B) < Q(".007")
    assert Q("3.8")+Q(B, B-1)*7*rate < Q("7.61")
    assert 22+Q(B, B-1)*(7*52+3*26+21) < 490
    assert Q(1, 80)+Q("7.61")/isqrt(B)+Q(490, B) < Q(".016")


def matched(b, p):
    d = deviation(b, p)
    x = Q("1.30")/p+Q(60, b)
    eta = Q(1, 2*p)+Q("7.61")/isqrt(b)+Q(490, b)
    w = 2*eta+Q(2682+N+100, b)
    gap = Q(".5163")-2*d-Q(".55")/p-x-eta-Q(259+1471+2682+120+30, b)
    return w, gap, Q(52, 3), Q(".0036")


def direct(b, p, tail):
    u = Q(1, p) if p else Q(0)
    if tail:
        level = Q(".020")+Q("66.85")*u-Q(40, b)
    else:
        level = Q(7, 16)-deviation(b, p)-Q(".55")*u-Q(30, b)
    eta = Q("2.865")*u+Q(81, b)
    w = 2*eta+Q(2534, B)+Q(N+100, b)
    gap = level-Q(5570, B)-eta-Q(146, b)
    return w, gap, 35, Q(".181")/36


def check():
    assert (3*27**2+1)//2+22*27 <= N and B-1 > 60*27**2
    assert Q(1280**2, 30*B)+Q("1.81") < Q("1.82")
    assert logq(Q(isqrt(B), 1280))[0]+Q("1.82") > 2
    assert logq(Q(2534))[0] > 4
    assert logq(1+Q(".036")*END)[1]+1+Q(1, 17) < 17
    velocity()
    profile()
    geometry()
    fraction(*DIRECT)
    fraction(*MATCHED)
    for name, rule, edges, weight in [
        ("matched", matched, (40, 256), MATCHED),
        ("direct", lambda b, p: direct(b, p, False), (256, 1280), DIRECT),
        ("binary", lambda b, p: direct(b, p, True), (1280, 0), DIRECT)
    ]:
        q, sig = weight
        margin = 1
        for b in (B, END):
            for p in edges:
                w, gap, slope, top = rule(b, p)
                for t in [0, top]:
                    n = max(Q(q), b*(w+t)/sig)
                    assert n/b < Q(".036")
                    margin = min(margin, gap+slope*t-n*logq(1+n)[1]/b)
        print(name, "minimum slack in millionths", margin*10**6//1)
        assert margin > Q(".0003")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
