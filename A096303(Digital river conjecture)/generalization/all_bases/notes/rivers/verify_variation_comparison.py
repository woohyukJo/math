"""Joint finite bounds for VariationComparison, without listing any base or cycle."""
from fractions import Fraction as Q
from verify_tapered_comparison import area, certificate, T, width_series, first_hits, activation

B = 2**38
PI = Q("3.14")
TAU = Q(350, 10**6)


def common():
    # Mean from the odd-denominator sum in TaperedComparison.
    for p, d in [(10, ".031"), (11, ".044"), (12, ".062"), (14, ".125"),
                 (16, ".245"), (17, ".341")]:
        D = Q(d)
        assert D/2+Q("2.28")*2**p/(PI**2*D*2**19) < D
    assert Q(".392")-Q(".062") == Q(".33")
    assert (1-Q(".392")/4096)**(-4096) < Q(1580, 1062)
    assert (1-Q(1, 4096))**(-4096) < Q(158, 58)
    assert Q(".375")-Q(".125") >= Q(".25")
    assert Q(".375")-Q(".245") >= Q(".13")
    assert Q(".375")-Q(".341") >= Q(".034")
    z = (1-Q(".475")/4096)**(-4096)
    assert z+Q(".001") < 1+1/z
    assert (1+Q(58, 4096))**4096 > 1000
    # Positive reward bound for the triangular average.
    assert Q(1000, 1)/PI < 320
    assert (1+Q("5.78")/4096)**4096 > 320
    assert (2+Q("5.78"))/PI < Q("2.5")
    assert Q(".001")+Q("2.5")*1001/2**19 + Q(5*B, 1000*(B-1)) < Q(".011")
    assert Q(4*B, 1000*(B-1)) < 1 and Q(B, 1001) > 1000
    assert (1+Q(30, 4096))**4096 > 2**42
    assert Q(1, 3000)+Q(40, B) < Q(".00034")
    assert Q(".00034")+Q(8, B) < Q(".00035")
    assert Q(".00035")/(1-Q(".00035")) < Q(".001")
    assert Q(".5163")-2*Q(".031")-Q(".012") > Q(".44")
    assert Q(".5163")-2*Q(".044")-Q(9, 1024)-Q(1280, B) > Q(".419")
    # Factor 2**-1 in P/sqrt(b) for the upper base interval.
    assert Q(".031")/2+Q("2.28")*2**11/(PI**2*Q(".031")*2**20) < Q(".031")


def weight(top, gap, width, u):
    assert (1+gap*u/4096)**4096 > 1+Q(2**top, u)
    exponent = width*u
    assert u >= 58 and exponent < Q(".475")
    return -(-exponent*10**6//1)


def short():
    hits = first_hits(B)
    assert Q("2.2")/(4*Q("2.002")) > Q(1, 4)
    assert Q(".00001")/(4*Q("2.002")) > Q(200, B)
    assert Q("1.2")+3+Q(1, 2)<5 and 2*200+100 < 600
    for p, J, a, u in [(11, 6, Q(".33"), 80), (12, 6, Q(".25"), 110),
                    (14, 6, Q(".13"), 210), (16, 6, Q(".034"), 725),
                    (17, 6, Q(".04"), 640), (17, 5, Q(1, 84), 2000)]:
        P = 2**p
        r = Q(1, P)+Q(".00001")
        for level in hits[:J-1]:
            needed, s, n = activation(B, level)
            assert Q(needed-1, B)+Q(2, B-1) < r and 2*n < B//10
        w, E = width_series(B, Q(13, 72) if J == 6 else Q(".04"), J)
        assert (J-1)*(r+E+Q(1, B)) < Q(".005")
        assert J*(r+E+Q(1, B)) < a
        gamma = Q(B, B-1)
        eta = Q(5, P)+Q(600, B)
        E0 = Q(1, 4*P)+Q(3, P*P)+Q(100, B)
        theta = Q(108, B)
        g = theta+Q(20, B)+E0+Q(205, B)
        assert 9*gamma/(2*P)+Q(10, B)+gamma*(g+theta) < eta
        assert Q(70, B) < theta+Q(20, B)
        assert g < Q(".001")
        rm = r-Q(2, B-1)
        assert g < rm/(2+rm)
        bottom = Q(1, 4*P)+Q(200, B)
        beta = r+Q("1.2")/P
        assert beta < Q(".002") and bottom < beta/(2+beta)/4
        assert beta-r+Q(3, P)+2*bottom+Q(100, B) < eta
        assert Q(".13")+w[-1]+r+eta+Q(20, B) < Q(".14")
        assert Q(1, 6)+eta+Q(10, B) < Q(".17")
        assert w[-1]+Q(4, B) < Q(".01") and 16*B**3+1 < 4*B**(J-1)
        assert (100*(J+1)+5)*B < B**J//4
        assert Q(9, P)+Q(1280, B) < Q(1, 42)-Q(1, 2**42-1)
        gap = a-(J-1)*(r+E+Q(1, B))-r-eta-Q(9, P)-Q(1298, B)
        width = w[-1]+r+2*eta+Q(29+3*42**2, B)
        print("profile row", p, J, "upper exponent in millionths", weight(42, gap, width, u))


def first_order():
    for t, eps in [(19, Q(".00395")), (20, Q(".0031"))]:
        E = Q(210, 2**t)+Q(70, B)
        assert E < eps/8 and E*2 < eps/(4+eps)
        assert TAU/8+eps/8+Q(".001")+Q(10, B) < eps/2
        assert Q(1, 192) > eps/4
        assert eps/(4+eps)-E > eps/32
    assert Q(112, 2**19)+Q(222, B) < Q(".00023")
    assert Q(322, B) < Q(".000004")
    assert Q(1, 6)+Q(".00026")+TAU/16+Q(6, B) < Q(".2")


def transfer(k, w, rates, drops):
    eta = Q(0)
    levels = [(20, 24), (200, 56)] if k == 5 else [(20, 32), (80, 48), (64, 32)]
    for j, (K, num) in enumerate(levels, 3):
        V = Q("3.2")+Q("1.01")*(k-1-j)
        th = Q(num, 10**6)
        E = (Q("1.006")*V/(3*th)+1000)/B
        assert 3*th >= Q(10000, B)
        assert E < Q(".02")*th and E <= 7*th/(8*V*K)
        assert Q(".003")+2*th < Q(".004")
        eta += Q("6.02")*th+Q(20, B)
    assert eta < Q(".000675")
    theta = Q(1, 2500)
    E = (Q("1.006")*Q("3.2")/Q(".05")+1000)/B
    assert Q(".05")+Q("3.02")*theta+Q(".005") < Q(".25")
    assert E < Q(".02")*theta
    assert E < 7*theta/(8*Q("3.2")*28000) and drops[k-4][30] <= 28000
    for t, eps, omega, a, u in [(40, ".00395", ".419", ".0029", 58),
                            (42, ".0031", ".44", ".00195", 64)]:
        eps, e = Q(eps), Q(a)
        assert eta+e+TAU < eps and eta+e+Q(".00026")+TAU/4 < eps
        gap = Q(omega)-eps-Q(".00025")-Q(2, B)
        width = 2*eps+Q(".00025")+Q(3*42**2+2, B)
        print("long row", k, t, "upper exponent in millionths", weight(t, gap, width, u))
    rho = TAU/32
    for j in range(3, k+1):
        v = Q(1, T//rates[j-3][15]+1)
        assert TAU/8 >= Q(1, 2**15) and v >= Q(1, 6200)
        G = TAU*v/32
        h = TAU/4
        E = (Q("1.003")*(w[j-3]+Q(".001"))/(h-Q(3, B))+150)/B
        assert E < G/2 and Q(150, B) < G/2
        assert E < TAU/512 and TAU/8+rho+2*E+2*h < TAU
        assert v*TAU/(8+v*TAU) > 3*G
        assert 3*G*(1-Q(".00025")-rho)-Q(150, B)-G/8-E > G
        assert G > Q(2, B) and 2*G < TAU/64
        if j < k:
            assert Q(".001")*v/(2+v/1000)-E > v/4000
            assert 10+Q(".001")/G+4000/v < B*TAU/16
    G = TAU/(32*6200)
    assert Q(32, Q(".0031"))+2 < B*TAU/16
    assert Q(70, B**2) < G/16 and Q(12, B**(k-1)) < G/16
    assert 16/rho*B**2+1 < (G/16)*B**(k-1)
    assert (100*k+5)*B < rho*B**k/4
    assert Q(6, B-1) < TAU/32
    assert Q(1, 6)+Q(".00395")+Q(10, B) < Q(".171")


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
