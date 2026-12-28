"""Weight and cost estimates for OrbitComparison."""
from fractions import Fraction as Q
from math import isqrt
from verify_tapered_comparison import area, certificate, T, width_series, first_hits, activation
from verify_variation_average import W, K

B = 2**36
PI = Q("3.14")
TAU = Q(".0006")


def common():
    for p, d in [(10, ".044"), (11, ".062"), (13, ".125"),
                (15, ".245"), (16, ".341")]:
        s = Q(d)
        assert s/2+Q("2.28")*2**p/(PI**2*s*2**18) < s
    assert Q(".001")+W*1001/2**18+Q(5*B, 1000*(B-1)) < Q(".016")
    assert Q(".5163")-2*Q(".044")-Q(".017") > Q(".411")
    assert Q(2*K*2**18, B//128)/PI < Q(".5")
    assert 3*Q(1, 2**18) < Q(".01")/(2*Q(22, 7))
    assert 10*K*32 < B//100
    assert (1-Q(".69")/4096)**(-4096)+Q(".001") < 2
    assert (1+Q(50, 4096))**4096 > 1000
    for p, fee in [(36, ".00465"), (37, ".0036")]:
        assert Q(".001")+Q(950, isqrt(2**p))+Q(100, B) < Q(fee)
        assert Q(950, isqrt(2**p))+Q(100, B) < Q(".005")


def weight(t, gap, width, u):
    assert (1+gap*u/4096)**4096 > 1+Q(2**t, u)
    exponent = u*width
    assert u >= 54 and width < Q(".02") and exponent < Q(".69")
    return -(-exponent*10**6//1)


def short():
    hits = first_hits(B)
    for p, J, a, u in [(10, 6, Q(".33"), 73), (11, 6, Q(".25"), 105),
                    (13, 6, Q(".13"), 200), (15, 6, Q(".034"), 715),
                    (16, 6, Q(".04"), 600), (16, 5, Q(1, 76), 1800)]:
        P = 2**p
        r = Q(".9")/P+Q(".00002")
        for level in hits[:J-1]:
            needed, s, n = activation(B, level)
            assert Q(needed-1, B)+Q(2, B-1) < r and 2*n < B//10
        w, E = width_series(B, Q(13, 72) if J == 6 else Q(".04"), J)
        assert (J-1)*(r+E+Q(1, B)) < Q(".005")
        assert J*(r+E+Q(1, B)) < a
        gamma = Q(B, B-1)
        eta = Q("4.06")/P+Q(600, B)
        E0 = Q(1, 4*P)+Q(3, P*P)+Q(100, B)
        theta = Q(108, B)
        g = theta+Q(20, B)+E0+Q(205, B)
        assert Q("7.2")*gamma/(2*P)+Q(10, B)+gamma*(g+theta) < eta
        assert r < Q(".001") and g < Q(".001")
        rm = r-Q(2, B-1)
        assert g < rm/(2+rm)
        bottom = Q(1, 4*P)+Q(200, B)
        beta = r+Q("1.3")/P
        assert beta < Q(".003") and bottom < beta/(2+beta)/4
        assert beta-r+Q("2.17")/P+2*bottom+Q(100, B) < eta
        assert Q(".13")+w[-1]+r+eta+Q(20, B) < Q(".14")
        assert Q(1, 6)+eta+Q(10, B) < Q(".171")
        assert w[-1]+Q(4, B) < Q(".01") and 16*B**3+1 < 4*B**(J-1)
        assert (100*(J+1)+5)*B < B**J//4
        gap = a-(J-1)*(r+E+Q(1, B))-r-eta-Q(9, P)-Q(1298, B)
        width = w[-1]+r+2*eta+Q(30+3*38**2, B)
        print("profile row", p, J, "upper exponent in millionths", weight(38, gap, width, u))


def first_order():
    for p, eps in [(36, Q(".00610")), (37, Q(".00520"))]:
        E = Q(210, isqrt(2**p))+Q(70, B)
        assert E < eps/6 and E*2 < 3*eps/(10+3*eps)
        assert TAU/8+eps/6+Q(".001")+Q(10, B) < 2*eps/5
        assert Q(1, 192) > 3*eps/10
        assert 3*eps/(10+3*eps)-E > eps/32
    assert Q(112, 2**18)+Q(222, B) < Q(".000435")
    assert Q(322, B) < Q(".000003")
    assert Q(1, 6)+Q(".00045")+TAU/16+Q(6, B) < Q(".2")


def transfer(k, w, rates, drops):
    assert 16*rates[0][5] >= T and 155*rates[1][11] >= T
    assert Q(".00050")/w[2] > Q(1, 30)
    assert Q(".00050")*32/(9*w[1]) > Q(1, 30)
    assert Q(1, 12)-Q(".044") > Q(1, 30)
    eta = Q(0)
    levels = [(16, 40), (155, 95)] if k == 5 else [(16, 49), (30, 54), (30, 42)]
    for j, (K0, num) in enumerate(levels, 3):
        V = Q("3.2")+Q("1.01")*(k-1-j)
        th = Q(num, 10**6)
        E = (Q("1.006")*V/(3*th)+1000)/B
        assert 3*th >= Q(10000, B)
        assert E < Q(".02")*th and E <= 31*th/(32*V*K0)
        assert Q(".003")+2*th < Q(".004")
        eta += Q("6.02")*th+Q(20, B)
    assert Q("1.005")*1250/1249 < Q("1.006")
    th = Q(".002")
    E = (Q("1.006")*Q("3.2")/Q(".04")+1000)/B
    assert Q(".04")+Q("3.02")*th+Q(".006") < Q(".25")
    assert Q("2.02")*th+Q(20, B) < Q(".005")
    assert E < 7*th/(8*Q("3.2")*28000) and drops[k-4][30] <= 28000
    d = Q(".0005") if k == 5 else Q(".000126")
    for t, eps, a, u in [(37, ".0061" if k == 5 else ".0062", ".00465", 54),
                      (38, ".0052", ".0036", 57)]:
        eps, e = Q(eps), Q(a)
        assert eta+e+TAU < eps and eta+e+Q(".00045")+TAU/4 < eps
        gap = Q(".411")-eps-d-Q(2, B)
        width = 2*eps+d+Q(3*38**2+4, B)
        print("long row", k, t, "upper exponent in millionths", weight(t, gap, width, u))
    rho = TAU/32
    assert 4*(11+3)+3*Q("1.005") < 64
    for j in range(3, k+1):
        v = Q(1, T//rates[j-3][14]+1)
        assert TAU/8 >= Q(1, 2**14) and v >= Q(1, 5100)
        G = TAU*v/32
        h = TAU/4
        E = (Q("1.005")*(w[j-3]+Q(".002"))/(h-Q(3, B))+64)/B
        assert E < G/2 and Q(64, B) < G/2
        assert E < TAU/512 and TAU/8+rho+2*E+2*h < TAU
        assert v*TAU/(8+v*TAU) > 3*G
        assert 3*G*(1-Q(".0005")-rho)-Q(64, B)-G/8-E > G
        assert G > Q(2, B) and 2*G < TAU/64
        if j < k:
            assert Q(".002")*v/(2+v/500)-E > v/2000
            assert 10+Q(".002")/G+2000/v < B*TAU/16
    G = TAU/(32*5100)
    assert Q(32, Q(".0052"))+2 < B*TAU/16
    assert Q(70, B**2) < G/16 and Q(12, B**(k-1)) < G/16
    assert 16/rho*B**2+1 < (G/16)*B**(k-1)
    assert (100*k+5)*B < rho*B**k/4 and Q(6, B-1) < TAU/32
    assert Q(1, 6)+Q(".0062")+Q(10, B) < Q(".174")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    common()
    short()
    first_order()
    rates, drops = certificate()
    widths = area(rates)
    for k in (5, 6):
        transfer(k, widths, rates, drops)
