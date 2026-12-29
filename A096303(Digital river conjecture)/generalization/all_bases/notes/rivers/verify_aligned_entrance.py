"""Direct profiles with one charge per aligned clock interval."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_frequency_grid import PI
from verify_seam_variation import mass
from verify_digit_profile import first_hits, width_series, activation
from verify_crossing_potential import log_bounds
from verify_harmonic_entrance import width

B, T = 2**25, 26
D = Q(13, 72)
PAIRS = [(1000000, 6275), (500000, 3392), (100000, 833),
         (30000, 301), (10000, 123)]
RADII = [3, 15, 95, 455, 1730]
WORDS = [(4100, 13, 64, 339), (4700, 13, 62, 328),
         (6000, 14, 59, 310), (9000, 15, 53, 278), (12000, 16, 49, 255)]


def word_check():
    for p, s, val, bound in WORDS:
        t = Q(1, s)
        x, y, z = Q(1), Q(0), Q(0)
        for _ in range(T):
            x, y, z = x+y*t+z*t*t, x, y+z
        assert (x+y+z)**1000 < Q(B, p)**1000*t**(T*val)
        v = Q(val, 1000)
        assert v-v/(2+2*v) >= Q(bound, 10000)
    assert Q(9, 8)**(100*T) < Q(B, 12000)**100*Q(1, 8)**(9*T)
    assert Q(".09")/2-Q(1, 255) > Q(".034")
    assert Q(1, 24) > Q(".034")


def cosine():
    x = Q(".85")
    assert x-x**3/6+x**5/120-x**7/5040 > Q(3, 4)
    assert (Q(3, 4)*(PI-x)-1)**2 > Q(7, 16)
    assert Q(1, 6)-Q(1, 31)-Q(1, 16) > Q(".07")
    assert Q(1, 5)-Q(1, 15)-Q(1, 16) > Q(".07")
    for k in range(7, 27):
        assert 2**(k-1)-1 > k*(k+1)


@cache
def last_width(seed, n):
    ws, E = width_series(B, seed, n, cell_error=Q(150, 131))
    assert E == Q(150, B)
    return ws[-1]


def rounding():
    # The boundary errors could all have the adverse sign. Their weighted
    # differences still telescope. Test arbitrary repeated slopes as well.
    rng = Random(150)
    for n in range(1, 131):
        w = sorted((rng.randrange(101) for _ in range(n)), reverse=True)
        e = [rng.randrange(200)] + [rng.randrange(11) for _ in range(n)]
        s = sum(v*(t-u) for v, t, u in zip(w, e[1:], e))
        assert s == w[-1]*e[-1]-w[0]*e[0]+sum((w[i-1]-w[i])*e[i] for i in range(1, n))
        assert s <= 10*w[0]


def gains():
    for j, level in enumerate(first_hits(B, 5, depth=20, parts=32,
                                         initial_gain=lambda x, b: b*x//(2*b+x))):
        need, _, n = activation(B, level, 1)
        assert Q(need, B)+Q(2, B-1) < Q(RADII[j], 10**6) and n < B//100
        print(j+2, need, n)
    assert 6+Q("1.18")+2 < 10 and 1+8*16+1+2*10 == 150


@cache
def permitted(q, j):
    return width(q, j)


def charge(p, n, seed, margin):
    top = 2*B
    r, total = Q(RADII[n-2], 10**6), Q(sum(RADII[:n-1]), 10**6)
    eta = (Q(n, 2)+Q(".90"))/p+Q(600, B)
    gap = margin-r-total-Q(n*151, B)-eta-Q(".80")/p-Q(128, B)
    w = last_width(seed, n)
    rate = w+r+2*eta+Q(30+3*T*T, B)
    assert gap > 0
    lo, hi = 180, 20000
    while hi > lo+1:
        mid = (lo+hi)//2
        u = Q(mid, 10)
        if u*gap > log_bounds(1+top/u)[1]:
            hi = mid
        else:
            lo = mid
    u = Q(hi, 10)
    assert u*gap > log_bounds(1+top/u)[1]
    q, j = next((q, j) for q, j in PAIRS if q*u <= B)
    assert u >= log_bounds(Q(q))[1]+4
    limit = permitted(q, j)
    g = Q(1, 4*p)+Q(3, p*p)+Q(433, B)
    beta = Q(B, B-1)
    assert Q(1, 16)+r+total+Q(n*151, B) < Q(".11")
    assert Q(1, 6)+eta+Q(10, B) < Q(".175")
    assert Q(".11")+r+eta+Q(20, B) < Q(".13")
    assert (n+Q("1.2"))*beta/(2*p)+Q(10, B)+beta*(g+Q(108, B)) < eta
    assert g < Q(".001") and w+Q(4, B) < Q(".01")
    assert u*rate < limit
    print(p, n, seed, margin*10**6//1, u, -(-u*rate*10**6//1), limit*10**6//1)


def broad():
    for p, high, h, n in [
        (512, 560, 5, 5), (560, 640, 5, 5), (640, 768, 4, 6),
        (768, 960, 4, 6), (960, 1250, 3, 6), (1250, 1500, 3, 6),
        (1500, 1700, 2, 6), (1700, 1850, 2, 6), (1850, 1900, 2, 6)
    ]:
        charge(p, n, D, Q(7, 16)-1/(h*PI)-high*mass(h)/isqrt(B))


def thin():
    charge(1900, 6, D, Q(".100"))
    for p, high in [(1900, 2100), (2100, 2250)]:
        charge(p, 5, Q(".118"), Q(7, 16)-1/(2*PI)-high*mass(2)/isqrt(B))
    charge(2250, 5, Q(".118"), Q(".07"))
    for p, high in [(2250, 2450), (2450, 2750), (2750, 3000), (3000, 3350)]:
        charge(p, 5, Q(".08"), min(Q(".07"), Q(7, 66)*(1-Q(high, isqrt(B)))))
    charge(3350, 5, Q(".08"), Q(".045"))
    for p, high in [(3350, 3650), (3650, 3800), (3800, 3900)]:
        charge(p, 5, Q(".045"), Q(7, 66)*(1-Q(high, isqrt(B))))
    for p, row in zip([3900, 4100, 4700, 6000, 9000], WORDS, strict=True):
        t = row[-1]
        charge(p, 5, Q(".045"), Q(t, 10000))
    charge(12000, 5, Q(".045"), Q(1, 52))


# P high, smoothing integer, mean error, k0, first width, M0, rounded last width
MIDDLE = [
    (48, 50, 25, 36, 5, 62, 691, 670),
    (50, 56, 23, 39, 6, 62, 694, 690),
    (56, 80, 18, 49, 6, 63, 704, 700),
    (80, 128, 13, 65, 6, 63, 714, 720),
    (128, 256, 8, 101, 7, 63, 766, 830),
    (256, 384, 6, 130, 8, 62, 808, 890),
    (384, 512, 5, 155, 9, 63, 833, 950),
]


def interval(p, high, smoothing, md, k, s, m, wc):
    d, seed, edge, w = Q(md, 1000), Q(s, 1000), Q(m, 1000), Q(wc, 10**6)
    assert 1/(PI*smoothing)+high*mass(smoothing)/isqrt(B) < d
    a = Q(".5")/p+Q(20, B)
    x, y = Q("1.32")/p+Q(1000, B), Q("2.82")/p+Q(1000, B)
    assert 1+Q(1, p)+Q(500, B) < Q("1.022")
    for err, H, scope in ((x, 3, Q("1.27")), (y, 6, Q("4.26"))):
        assert H*Q(1, 2*p)+Q(1, 4*p)+Q(3, p*p)+Q(600, B) < a+err
        assert scope+err+Q("1.5")+d < H
    assert Q(1, 4*p)+Q(3, p*p)+Q(133, B) < Q(1, p)
    u, v = Q(".581")-2*d, Q(".582")+2*d
    lo, hi = u-log_bounds(1+u)[1], min(D, v-log_bounds(1+v)[0])
    factor = 1+(1-2*d)/v
    assert 1/(factor**k-1)+1/(factor**(k-1)-1)+2*x < lo
    assert 1/(factor**(k-1)-1) < Q(".1") and Q(".5")-d-2*y > Q(1, k)
    assert Q(1, 6)+x+Q(".1") < Q(".5")-d and hi+2*x < Q(".5")
    assert (hi+2*x)*(1+2*d+2*y)/4 < seed
    pmax = min(Q(1, 6), Q(".031408")+d)+x
    assert Q(".5")+pmax+d+y < edge
    seq, E = width_series(B, seed, 4, cell_error=Q(150, 131), negative_intercept=edge)
    assert seq[-1] < w and E == Q(150, B)
    # Full-mesh first gain, with two hits.
    r = Q({5:395, 6:440, 7:485, 8:525, 9:565}[k], 10**6)
    for level in first_hits(B, 3, depth=22, initial_gain=lambda z, b: min(z, b//2)//(k+2)):
        need, _, n = activation(B, level)
        assert Q(need, B)+Q(2, B-1) < r and 2*n < B//10
    # Front and back motion.
    h = Q(1000, 10**6)
    assert Q("1.022")*1250/1249 < Q("1.023")
    assert pmax < Q(".172") and Q("4.18")+Q(".5")+d+y < Q("5.15")
    rate = (Q("1.023")*Q("5.2")/h+800)/B
    rho, adverse = k*rate, rate+Q(1221, B)
    extra = Q({5:2150, 6:2340, 7:2520, 8:2710, 9:2890}[k], 10**6)
    assert h+Q(B, B-1)*(rho+adverse)+Q(1, B) < extra
    assert adverse < Q(".001") and rho < Q(".003")
    assert -Q(1, 16)-x-4*r-Q(700, B) > Q("-.11")
    intervals = [(B, 4*B//3), (4*B//3, 2*B)] if p <= 50 else [(B, 2*B)]
    for base, top in intervals:
        correction = extra
        if base > B:
            h = Q(".00088")
            rate = (Q("1.023")*Q("5.2")/h+800)/base
            rho, adverse = k*rate, rate+Q(1221, base)
            correction -= Q(".00028")
            assert h+Q(B, B-1)*(rho+adverse)+Q(1, B) < correction
        eta = a+correction
        assert pmax+eta+Q(20, B) < Q(".18")
        gap = max(Q(".5163")-2*d, Q(".4375")-d)-x-Q(".0023")-eta-4*r-Q(700, B)
        wt = w+r+2*eta+Q(2058, B)
        u = next(Q(i, 10) for i in range(290, 610)
                 if Q(i, 10)*gap > log_bounds(1+top/Q(i, 10))[1])
        print("middle", p, high, base, k, u, -(-u*wt*10**6//1))
        assert u >= log_bounds(Q(500000))[1]+4 and 500000*u <= B
        assert u*wt < permitted(500000, 3392)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    word_check()
    cosine()
    rounding()
    gains()
    assert Q(".96")-Q(".11")-Q(B, B-1)*Q(".02") > Q(".75")
    assert 16*B**3+1 < 4*B**4 and 705*B < B**5//4
    broad()
    thin()
    for row in MIDDLE:
        interval(*row)
