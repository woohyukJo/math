"""Rational bounds for MiddleDepth and ReturnMoments, without phase lists."""
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_interval_band import logq
from verify_return_growth import direct as direct_counts, launch
from verify_spacing_bounds import short_bound

B = 2**21
END = 2**27
N = short_bound(22)
PI = Q("3.14159")
MATCHED = 48000, Q(".955")
DIRECT = 14000, Q(".939")
TAIL = 4608, Q(".914")


def mass_error(b, p):
    # Uniform bound (P^2/b)^(1/3)/2 by ReflectionEnergy.
    l, r = 0, 10**9
    while r > l+1:
        t = (l+r)//2
        if 8*b*t**3 < p*p*10**27:
            l = t
        else:
            r = t
    x = Q(r, 10**9)
    assert 8*b*x**3 >= p*p
    return x


def binary():
    def target(z):
        return Q(".021")+Q(59, z)

    # Moment range up to 1024. Use the tangent to 3t/4 + t^2/2.
    for z in [864, 1024]:
        t = Q(".5")-mass_error(B, z)
        assert t > Q(".10") and min(Q(".09"), Q(".85")*t-Q(".005")) > target(z)

    for r in range(22, 28):
        scale = isqrt(B*2**(r-1))
        c2 = 2*(r+1)+comb(r, 2)
        c3 = 3*(r+1)+2*comb(r, 2)+comb(r, 3)
        endpoints = [Q(1024), Q(8800)]
        cut = Q(scale, c3-c2)
        if endpoints[0] < cut < endpoints[1]:
            endpoints.append(cut)
        for z in endpoints:
            v2, v3 = [(j-c*z/scale)/(r-1) for j, c in [(2, c2), (3, c3)]]
            u = (3-(c2+1)*z/scale)/r
            assert v2 >= Q(".036")
            assert Q(".75")*(Q(1, 16)+v2) > target(z)
            assert Q(".93")*max(v2, v3)-Q(".0081") > target(z)
            assert Q(".75")*u-u*u/7 > target(z)
    assert Q(".75")*(Q(1, 27)-Q(1, B-1)) > target(8800)
    assert Q(".09") > target(864)
    assert Q(1, 27)-Q(1, B-1)-Q(".03") > (Q("1.8")/864+Q(4, B))*B/(B-1)
    M = 2+Q(".6")*END/864
    assert 2*logq(M/6)[1] < 20
    a = Q(".6")/864+Q(30, B)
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
    # PrimitiveReward for P >= 40 at b >= 2B.
    h, x, y = Q(1, 300), Q(1, 1100), Q(1, 4300)
    base = 2*B
    root = isqrt(base)
    def lw(a):
        return Q("1.5")+max(0, logq(1/(PI*a))[1])
    u = x/3+lw(h)*lw(40*x)/(PI**2*root)
    v = Q(base, base-1)*(1/h-1)*(2*y/3+lw(40*y)/(PI*root))
    assert v < 1
    z = (Q(".5")+v/(3*(1-v)))*(Q(base, base-1)*(1/h-1))**2/(12*base)
    loss = 2*u+z/40
    e = loss+(10+logq(base)[1])/base
    assert h+z+Q(base, base-1)*loss+e/(1-e) < Q(".0102")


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
    a, h = Q(".548"), Q(".236")
    m = len(poly)-1
    c = [sum(x*comb(j, k)*a**(j-k)*h**k for j, x in enumerate(poly) if j >= k)
         for k in range(m+1)]
    for i in range(m+1):
        assert sum(c[j]*Q(comb(i, j), comb(m, j)) for j in range(i+1)) > 0


def return_bounds():
    for p, base, d, rms, u, v, width in [
        (256, B, ".158", ".0511", ".548", ".625", None),
        (56, B, ".058", ".0112", ".573", ".591", ".135"),
        (48, 2*B, ".042", ".00677", ".577", ".587", ".130"),
    ]:
        d, rms, u, v = map(Q, (d, rms, u, v))
        assert mass_error(base, p) < d and Q(p*p, 12*base) <= rms*rms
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
        if width:
            assert v-logq(1+v)[0]+rms/(2*(1-d)**2)+d*d/(2*(1-d)) < Q(width)
    for d, u, v, w, radii, margin, cap, q in [
        (".042", ".577", ".587", ".130", (".029", ".012", ".005"), ".050", ".066", ".007"),
        (".058", ".573", ".591", ".135", (".034", ".014", ".006"), ".045", ".074", ".018"),
    ]:
        d, u, v, w, margin, cap, q = map(Q, (d, u, v, w, margin, cap, q))
        l, h = 1+(1-2*d)/(v+d), 1+(1+2*d)/(u-d)
        r, s, t = map(Q, radii)
        for j, b in [(4, r), (5, s), (6, t)]:
            assert (l**j-1)*b > 1
        for j, b in [(1, w), (2, margin)]:
            assert h**j*(1+v+d)*(b+b*b/(2*(1-b/3))) < 1+b-w
        assert v+w < 1-d and cap > r > s > t
        pos = (cap-r)/3+(r-s)/4+(s-t)/5
        neg = (w-cap)/3-min(margin, w-cap)/12
        assert pos > neg and u-Q(".5")-cap-neg > -q
    polynomial_bound(3, ".215", ".053")
    polynomial_bound(7, ".018", ".00864")
    a = Q(".548")
    assert (1-(1+a)**-3)/3-(a/(1+a))**2 < Q(".38")**2
    assert (1+Q(".158")/(1-Q(".158"))) < Q("1.2")


def geometry():
    assert Q(3)*(1-2*Q(".158")) > 2*Q(".784")
    assert Q(".125")+Q(".1") < Q(".5")-Q(".158")
    assert Q(".125")+1+Q(".1") < Q("1.5")-Q(".158")
    for speed, offset, domain in [(Q("2.88"), Q("1.21"), Q("1.18")),
                                  (Q(5), Q("2.8"), Q("3.18"))]:
        assert domain+offset/40+Q(60, B)+Q("1.658") < speed
        assert speed/2+Q(".0005")-Q(".25")+speed/160 < offset
    assert Q(".25")+Q(5, 160)+Q(12*256, B) < 1
    assert Q(".125")+Q("1.21")/40+Q(60, B) < Q(".156")
    assert Q(".5")+Q(".156")+Q(".17") < Q(".85")
    assert Q(".41")**2 < 4*Q(".16")*4*Q(".066")
    for p, b in [(40, 2*B), (48, B), (128, B), (256, B)]:
        d = mass_error(b, p)
        x, y = Q("1.21")/p+Q(60, B), Q("2.8")/p+Q(60, B)
        rms = Q(".0511")*p/256
        assert d+y < Q(".17") and d+2*y < Q(".25")
        for seed in [Q(".577") if p == 40 else Q(".548"), Q(".625")]:
            v = seed+d
            low = Q(".548")-logq(Q("1.548"))[1]+(seed-Q(".548"))*548/1548
            low -= Q(".38")*rms+Q("1.2")*rms**2
            ratio = v/(1+seed-d)

            def radius(k):
                down = (Q(".215")*v-Q(".053") if k == 4
                        else Q(".018")*(v-Q(".48")))/(Q("1.548")-d)
                return max(ratio**k/(1-ratio**k), down)
            assert low > Q(".087") and radius(4) < Q(".1")
            assert radius(4)+radius(8)+2*x < low, (p, seed, float(low-radius(4)-radius(8)-2*x))
        if p <= 128:
            v = Q(".625")+d
            assert v-logq(1+v)[0]+2*x+Q(".16")*(1+2*d+2*y) < Q(".41")
        if p >= 128:
            assert Q(".181")+2*x+Q(".16")*(1+2*d+2*y) < Q(".41")
    assert 1+Q(1, 40)+Q(22, B) < Q("1.026")
    assert 18+7*Q("1.026") < 26
    assert Q("3.22")*isqrt(B) > 1400
    rate = Q("2.01")*Q("1.026")/Q("3.22")
    r = rate/isqrt(B)+Q(52, B)
    assert 4*r < Q(".018") and r+Q(3*26+21, B) < Q(".007")
    assert Q("3.22")+Q(B, B-1)*5*rate < Q("6.44")
    assert 22+Q(B, B-1)*(5*52+3*26+21) < 390
    assert Q(1, 80)+Q("6.44")/isqrt(B)+Q(390, B) < Q(".018")
    assert Q(".156")+Q(".018")+Q(20, B) < Q(".179")
    assert -Q(1, 16)-Q("1.21")/40-Q(60+72+556+980+52, B) > -Q(".11")


def profile():
    for j in range(21, 27):
        t = 2**(j-21)
        assert short_bound(j+1)**2 <= t*N*N
        for actual, cap in zip(direct_counts(j), (29, 235, 1357), strict=True):
            assert actual**2 <= cap**2*t
        for actual, cap in zip(launch(j, 4), (72, 556, 980), strict=True):
            assert actual**2 <= cap**2*t
    assert Q(29+235+2*1357+112, B) < Q(1, 54)
    assert Q(1, 6)+Q("2.865")/256+Q(81, B) < Q(".18")
    assert Q(5)+Q(1, 6) < Q("5.2")*(1-Q(1, B))
    assert Q("5.201")/2+Q(".25")+Q("5.2")/(4*256) < Q("2.865")
    assert Q(1, 4*256)+Q("5.2")/(4*256**2)+Q(4*9+1+2*9**2, B) < Q(".05")
    assert Q(".94")-Q(".11")-Q(".05")*B/(B-1) > Q(".75")
    x = Q(".1575")
    assert 8*x**3*B > 256**2
    assert mass_error(B, 864) < Q(".355")
    assert (Q(".5")+Q(1, 6)+4+Q(".355"))*B/(B-1) < Q("5.03")
    assert Q(14, 3)/2+Q(".001")/2+Q(".25")+Q("5.03")/(4*256)+x/6 < Q("2.617")-Q("5.03")/(2*B)
    assert x/(3*256) < Q(".000206")
    assert Q("2.617")+Q(".000206")*864 < Q("2.865")
    assert Q(".125")+Q(".1")+Q(".03") < Q(".5")-Q(".158")
    assert Q(".125")+1-Q(".087")+Q(".1")+Q(".031") < Q("1.18")


def matched(b, p, floor, penalty):
    d = mass_error(b, p)
    x = Q("1.21")/p+Q(60, b)
    eta = Q(1, 2*p)+Q("6.44")/isqrt(b)+Q(390, b)
    scale = isqrt(B*b)
    w = 2*eta+Q(980+N, scale)+Q(100, b)
    g = Q(".5")+floor-d-penalty-x-eta-Q(72+556+980, scale)-Q(150, b)
    return w, g


def direct(b, p):
    scale = isqrt(B*b)
    eta = Q("2.617")/p+Q(".000206")+Q(81, b)
    w = 2*eta+Q(1357+N, scale)+Q(100, b)
    g = Q(7, 16)-mass_error(b, p)-Q(".55")/p-Q(30, b)
    return w, g-Q(3090, scale)-eta-Q(146, b)


def binary_tail(z):
    u = Q(1, z) if z else Q(0)
    eta = Q("2.865")*u+Q(81, B)
    w = 2*eta+Q(1357+N+100, B)
    g = Q(".021")+Q("56.58")*u-Q(40, B)
    return w, g-Q(3090+146, B)-eta


def test(b, params, weight, matched=False):
    w, gap = params
    top = Q(".0036") if matched else Q(".181")/36
    slope = Q(52, 3) if matched else Q(35)
    q, sig = weight
    assert (w+top)/sig < Q(".04") and Q(q, b) < Q(".04")
    assert slope*sig > 1+logq(1+Q(".04")*END)[1]
    assert b*w > 600
    n = max(Q(q), b*w/sig)
    return gap-n*logq(1+n)[1]/b


def check():
    assert 27**2*60 < B-1 and N == 407
    assert logq(600)[0] > 4
    assert logq(1+Q(".04")*END)[1]+1+Q(1, 17) < 17
    binary()
    charge()
    return_bounds()
    geometry()
    profile()
    for q, sig in [MATCHED, DIRECT, TAIL]:
        fraction(q, sig, short_bound(27))
    data = []
    for lo, p, q, floor, penalty in [
        (2*B, 40, 48, Q("-.007"), Q(".0102")),
        (B, 48, 56, Q("-.018"), Q(".012")),
        (B, 56, 256, -Q(1, 16), Q(".012")),
    ]:
        assert penalty == Q(".0102") or Q(".55")/48+Q(30, B) < penalty
        data.extend(("matched", b, a, test(b, matched(b, a, floor, penalty), MATCHED, True))
                    for b in (lo, END) for a in (p, q))
    for b in [B, END]:
        data.append(("direct", b, 256, test(b, direct(b, 256), DIRECT)))
    data.append(("direct", B, 864, test(B, direct(B, 864), DIRECT)))
    for z in [864, 0]:
        data.append(("binary", B, z, test(B, binary_tail(z), TAIL)))
    assert len(data) == 17
    for tag in ("matched", "direct", "binary"):
        worst = min((s, b, p) for label, b, p, s in data if label == tag)
        print(tag, "minimum slack in millionths", worst[0]*10**6//1, "at", worst[1:])
        assert worst[0] > Q(".0002")
    print("All 17 endpoint bounds passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
