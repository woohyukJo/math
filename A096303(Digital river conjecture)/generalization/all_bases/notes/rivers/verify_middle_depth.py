"""Rational endpoint checks in MiddleDepth, no moduli or phase lists."""
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_digit_profile import first_hits, activation
from verify_interval_band import launch, logq
from verify_spacing_bounds import short_bound

B = 2**22
END = 2**27
N = short_bound(27)
PI = Q("3.14159")
MATCHED = 60000, Q(".958")
DIRECT = 10240, Q(".934")


def deviation(b, p):
    root = isqrt(b)
    return Q(2*p, b) + Q(p, root)*(logq(Q(root, p))[1]+Q("1.82"))/PI


def mass_error(b, p):
    # x=(p^2/(4b))^(1/3), rounded up at 10^-9.
    l, r = 0, 400000000
    while r > l+1:
        t = (l+r)//2
        if 4*b*t**3 < p*p*10**27:
            l = t
        else:
            r = t
    x = Q(r, 10**9)
    assert 4*b*x**3 >= p*p
    return x-Q(".24")*x*x


def binary():
    def target(p):
        return Q(1, 28)+Q(76, p)
    for r in range(23, 28):
        base = 2**(r-1)
        last = 10000*2**(r-23)
        c2 = 2*(r+1)+comb(r, 2)
        c3 = 3*(r+1)+2*comb(r, 2)+comb(r, 3)
        for lo, hi, count, deficit in [(1024, 2048, 3, c3), (2048, last, 2, c2)]:
            for p in (lo, hi):
                assert (count-Q(deficit*p, base))/(r-1) > target(p)
        # On the upper half use four zero positions on the first
        # interval, three on the second.
        assert (4-Q((c3+1)*2048, base))/r > Q(".123")
        assert (3-Q((c2+1)*last, base))/r > Q(".075")
        assert Q(1, r)-Q(1, base-1) > target(last)
    assert Q(".123")-Q(1, 126) > target(1024)
    assert Q(1, 7)-Q(8, 7*49) > target(1024)
    assert Q(".075")-Q(1, 1022) > target(2048)
    assert Q(".1")-Q(8, 700) > target(2048)
    assert Q(1, 16) > target(1024)/3
    assert target(1024) < Q(1, 8)
    assert Q(".85")*target(1024)-Q(".005") < Q(".09")
    assert Q(".85")/28-Q(".005") > Q(".02535")
    assert Q(".85")*76-Q("2.42") == Q("62.18")
    assert Q(1, 28)-Q(".03") > (Q("1.8")/1024+Q(4, B))*B/(B-1)
    M = 2+Q(".6")*END/1024
    assert 2*logq(M/6)[1] < 20
    a = Q(".6")/1024+Q(30, B)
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


def fraction(q, sig, n0=1700):
    j = (isqrt(6400*q)+q)//160
    assert 5 <= j <= q//20
    h = sum(Q(1, i) for i in range(1, j+1))
    a = 1+logq(j)[0]+Q(".98")/q-Q(j, q)*(4+logq(Q(q, j))[1])
    assert sig < 1-Q(2, q)
    assert sig < (Q(".38")-Q(10, q))*(1+h)/Q("1.388")-Q(2*j, q)
    assert Q(17, 18)/Q(".04") > max(13, logq(q)[1]+4)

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
        assert 0 < e < 17 and 17*e > sig*(17+mu+Q(n0+3, q)-e)


def charge():
    # PrimitiveReward for P >= 40.
    h, x, y = Q(1, 300), Q(1, 1100), Q(1, 4300)
    root = isqrt(B)
    def lw(a):
        return Q("1.5")+max(0, logq(1/(PI*a))[1])
    u = x/3+lw(h)*lw(40*x)/(PI**2*root)
    v = Q(B, B-1)*(1/h-1)*(2*y/3+lw(40*y)/(PI*root))
    assert v < 1
    z = (Q(".5")+v/(3*(1-v)))*(Q(B, B-1)*(1/h-1))**2/(12*B)
    loss = 2*u+z/40
    e = loss+(10+logq(B)[1])/B
    assert h+z+Q(B, B-1)*loss+e/(1-e) < Q(".0102")


def polynomial_bound(n, slope, intercept):
    def multiply(a, b):
        out = [Q(0)]*(len(a)+len(b)-1)
        for j, x in enumerate(a):
            for k, y in enumerate(b):
                out[j+k] += x*y
        return out

    den = multiply([comb(n, j) for j in range(n+1)], [1, 2])
    den[n] += 1
    poly = multiply(den, [-Q(intercept), Q(slope)])
    poly[n] -= 2
    poly[n+1] -= 2
    a, h = Q(".55"), Q(".22")
    m = len(poly)-1
    c = [sum(x*comb(j, k)*a**(j-k)*h**k for j, x in enumerate(poly) if j >= k)
         for k in range(m+1)]
    for i in range(m+1):
        assert sum(c[j]*Q(comb(i, j), comb(m, j)) for j in range(i+1)) > 0


def return_bounds():
    # The first two moments of the affine error.
    for p, d, rms, u, v in [(256, Q(".156"), Q(".03609"), Q(".558"), Q(".611")),
                             (48, Q(".042"), Q(".00677"), Q(".577"), Q(".587"))]:
        assert deviation(B, p) < d and Q(p*p, 12*B) <= rms*rms
        assert u > d
        for y, left in [(u, True), (v, False)]:
            s = 10**8
            variance = rms*rms/(3*(y*(1+y))**3)
            delta = Q(isqrt(variance.numerator*s*s//variance.denominator)+1, s)
            assert delta**2 > variance
            if left:
                assert logq(1+1/y)[0]-delta > 1
            else:
                assert logq(1+1/y)[1]+delta+rms*rms/(y*y*(y-d)) < 1
        if p == 48:
            assert v-logq(1+v)[0]+rms/(2*(1-d)**2)+d*d/(2*(1-d)) < Q(".130")
    # For the short-interval area test.
    l = 1+Q(".916")/Q(".629")
    h = 1+Q("1.084")/Q(".535")
    for j, s in [(4, Q(".029")), (5, Q(".012")), (6, Q(".005"))]:
        assert (l**j-1)*s > 1
    for j, s in [(1, Q(".13")), (2, Q(".05"))]:
        assert h**j*Q("1.629")*(s+s*s/(2*(1-s/3))) < 1+s-Q(".130")
    pos = Q(".037")/3+Q(".017")/4+Q(".007")/5
    neg = Q(".064")/3-Q(".05")/12
    assert pos > neg and Q(".077")-Q(".066")-neg > -Q(".007")
    polynomial_bound(3, ".215", ".053")
    polynomial_bound(7, ".018", ".00882")


def geometry():
    assert Q(3)*(1-2*Q(".156")) > 2*Q(".767")
    assert Q(".111")+Q(".1") < Q(".5")-Q(".156")
    assert Q(".111")+1+Q(".1") < Q("1.5")-Q(".156")
    for speed, offset, domain in [(Q("2.88"), Q("1.21"), Q("1.18")),
                                  (Q(5), Q("2.8"), Q("3.18"))]:
        assert domain+offset/40+Q(60, B)+Q("1.656") < speed
        assert speed/2+Q(".0005")-Q(".25")+speed/160 < offset
    assert Q(".25")+Q(5, 160)+Q(12*256, B) < 1
    assert Q(".111")+Q("1.21")/40+Q(60, B) < Q(".142")
    assert Q(".5")+Q(".142")+Q(".17") < Q(".85")
    assert Q(".41")**2 < 4*Q(".16")*4*Q(".066")
    for p in (40, 128, 256):
        d = deviation(B, p)
        x = Q("1.21")/p+Q(60, B)
        y = Q("2.80")/p+Q(60, B)
        rms = Q(".03609")*p/256
        assert d+y < Q(".17") and d+2*y < Q(".25")
        for seed in [Q(".558"), Q(".611")]:
            v = seed+d
            low = Q(".558")-logq(Q("1.558"))[1]+(seed-Q(".558"))*558/1558-rms/2-2*rms**2
            ratio = v/(1+seed-d)
            def radius(k):
                down = ((Q(".215")*v-Q(".053")) if k == 4
                        else Q(".018")*(v-Q(".49")))/(Q("1.558")-d)
                return max(ratio**k/(1-ratio**k), down)
            assert low > Q(".09") and radius(4) < Q(".1")
            assert radius(4)+radius(8)+2*x < low
        if p <= 128:
            v = Q(".611")+d
            assert v-logq(1+v)[0]+2*x+Q(".16")*(1+2*d+2*y) < Q(".41")
        if p >= 128:
            assert Q(".1735")+2*x+Q(".16")*(1+2*d+2*y) < Q(".41")
    counts = [launch(i, 4) for i in range(22, 27)]
    assert tuple(map(max, zip(*counts))) == (195, 1160, 2124)
    assert -Q(1, 16)-Q("1.21")/40-Q(60+195+1160+2124+52, B) > -Q(".11")
    # Matched transfer at h=3.22/sqrt(b).
    assert 1+Q(1, 40)+Q(22, B) < Q("1.026")
    assert 18+7*Q("1.026") < 26
    assert Q("3.22")*isqrt(B) > 1400
    rate = Q("2.01")*Q("1.026")/Q("3.22")
    r = rate/isqrt(B)+Q(52, B)
    assert 4*r < Q(".018") and r+Q(3*26+21, B) < Q(".007")
    assert Q("3.22")+Q(B, B-1)*5*rate < Q("6.44")
    assert 22+Q(B, B-1)*(5*52+3*26+21) < 390
    assert Q(1, 80)+Q("6.44")/isqrt(B)+Q(390, B) < Q(".016")
    assert Q(".142")+Q(".016")+Q(20, B) < Q(".179")


def profile():
    # Use the left end for the count and the right end for the reductions.
    for i in range(22, 27):
        t = 2**i
        for a, b in [(t, 3*t//2), (3*t//2, 2*t)]:
            rows = first_hits(a, 3, depth=i-6, parts=32, initial_gain=lambda z, h: h*z//(2*h+z))
            for row, bound in zip(rows, (150, 600, 3072), strict=True):
                need, s, n = activation(a, row, 1)
                assert (Q(need, a)+Q(2, a-1))**4 * B*b**3 < bound**4
                assert s > 0 and n < a//100
    assert Q(150+600+2*3072+112, B) < Q(1, 54)
    assert Q(1, 6)+Q("2.865")/256+Q(81, B) < Q(".18")
    assert Q(5)+Q(1, 6) < Q("5.2")*(1-Q(1, B))
    assert Q("5.201")/2+Q(1, 4)+Q("5.2")/(4*256) < Q("2.865")
    assert Q(1, 4*256)+Q("5.2")/(4*256**2)+Q(4*9+1+2*9**2, B) < Q(".05")
    assert Q(".94")-Q(".11")-Q(".05")*B/(B-1) > Q(".75")
    # Variance to supremum and the tangent at P=256.
    z = Q(".4")
    assert 4*B*z**3 > 1024**2 and 3*z < 2
    assert Q(".03")-Q(".0372")*z-Q(".018424")*z*z > 0
    x = Q(".1575")
    assert x**3 > Q(256**2, 4*B)
    derivative = Q(2, 3)*x*(1-Q(".48")*x)
    assert derivative < Q(".098") and x-Q(".24")*x*x-derivative < Q(".055")
    assert (Q(".5")+Q(1, 6)+4+Q(".36"))*B/(B-1) < Q("5.04")
    assert Q(".5")+Q(1, 6)+4+Q(".055")+Q("5.04") / (B-1) < Q("4.726")
    assert Q("4.727")/2+Q(".25")+Q("5.04")/(4*256) < Q("2.625")
    assert Q(".098")/2 < Q(".05")


def matched(b, p, end):
    d = deviation(b, p)
    x = Q("1.21")/p+Q(60, b)
    eta = Q(1, 2*p)+Q("6.44")/isqrt(b)+Q(390, b)
    w = 2*eta+Q(2124+N+100, b)
    q = -Q(".007") if end <= 48 else -Q(1, 16)
    gap = Q(".5")+q-d-Q(".0102")-x-eta-Q(195+1160+2124+150, b)
    return w, gap, Q(52, 3), Q(".0036")


def direct(b, p, tail):
    u = Q(1, p) if p else Q(0)
    if tail:
        level = Q(".02535")+Q("62.18")*u-Q(40, b)
        eta = Q("2.865")*u+Q(81, b)
    else:
        level = Q(7, 16)-mass_error(b, p)-Q(".55")*u-Q(30, b)
        eta = Q("2.63")*u+Q(1, 5120)+Q(81, b)
    den = isqrt(isqrt(B*b**3))
    w = 2*eta+Q(3072, den)+Q(N+100, b)
    gap = level-Q(6894, den)-eta-Q(146, b)
    return w, gap, 35, Q(".181")/36


def check():
    assert 27**2*60 < B-1 and N == 543
    assert all(short_bound(j) <= N for j in range(14, 28))
    assert Q(256**2, 30*B)+Q("1.81") < Q("1.82")
    assert logq(Q(isqrt(B), 256))[0]+Q("1.82") > 2
    assert logq(600)[0] > 4
    assert logq(1+Q(".04")*END)[1]+1+Q(1, 17) < 17
    binary()
    charge()
    return_bounds()
    geometry()
    profile()
    fraction(*DIRECT, N)
    fraction(*MATCHED, N)
    for name, rule, edges, weight in [
        ("matched", lambda b, p: matched(b, p, 48), (40, 48), MATCHED),
        ("matched", lambda b, p: matched(b, p, 256), (48, 256), MATCHED),
        ("direct", lambda b, p: direct(b, p, False), (256, 1024), DIRECT),
        ("binary", lambda b, p: direct(b, p, True), (1024, 0), DIRECT)
    ]:
        q, sig = weight
        margin = 1
        for b in (B, END):
            for p in edges:
                w, gap, slope, top = rule(b, p)
                for t in [0, top]:
                    n = max(Q(q), b*(w+t)/sig)
                    assert n/b < Q(".04"), (name, p, b, float(n/b))
                    margin = min(margin, gap+slope*t-n*logq(1+n)[1]/b)
        assert isinstance(margin, Q)
        print(name, edges, "minimum slack in millionths", margin*10**6//1)
        assert margin > Q(".0006")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
