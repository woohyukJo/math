"""Cost and passage checks for ShiftedComparison at 2**34 <= b < 2**36."""
from fractions import Fraction as Q
from math import isqrt
from verify_tapered_comparison import area, certificate, T, width_series, first_hits, activation
from verify_central_costs import directed

B = 2**34
PI = Q("3.14")
TAU = Q(".00048")


def common():
    for P, d in [(256, ".031"), (400, ".038"), (525, ".044"), (620, ".047"),
                 (700, ".05"), (1024, ".061"), (1536, ".075"),
                 (4096, ".125"), (16384, ".245"), (32768, ".341")]:
        s = Q(d)
        assert s/2+Q("2.28")*P/(PI**2*s*2**17) < s, P
    # The graph uses the original single smoothing at s = 1/1000.
    assert Q(".001")+Q("2.5")*501/2**17+Q(5*B, 500*(B-1)) < Q(".021")
    assert Q(1, 1500)+Q(50, B) < Q(".0007")
    assert Q(".5163")-2*Q(".031")-Q(".022") > Q(".401")
    for p, d in [(256, ".038"), (400, ".044"), (525, ".047"), (620, ".05"), (700, ".061")]:
        need = Q(".401") if p < 700 else Q(".38")
        assert Q(".5163")-2*Q(d)-Q(9, p)-Q(1280, B) > need
    assert (1-Q(".69")/4096)**(-4096)+Q(".001") < 2
    assert (1+Q(50, 4096))**4096 > 1000
    assert Q("5.8")/(2*700)+Q(1, 4*700)+Q(3, 700**2)+Q(600, B) < Q(".00453")
    assert Q("2.2")/(2*700)+Q(10, B) < Q(".0016")
    assert Q(1, 4*700)+Q(3, 700**2)+Q(200, B) < Q(".000365")
    assert Q("1.01")*1250/1249 < Q("1.011")


def weight(t, gap, width, u):
    assert (1+gap*u/8192)**8192 > 1+Q(2**t, u), (float(gap), u, t)
    assert u >= 52 and width < Q(".02") and u*width < Q(".69")
    return -(-u*width*10**6//1)


def short():
    hits = first_hits(B)
    for P, J, a, u in [(1024, 6, Q(".30"), 74), (1536, 6, Q(".25"), 95),
                    (4096, 6, Q(".13"), 180), (16384, 6, Q(".034"), 610),
                    (32768, 6, Q(".04"), 520), (32768, 5, Q(1, 72), 1500)]:
        r = Q(".9")/P+Q(".00004")
        for level in hits[:J-1]:
            needed, s, n = activation(B, level)
            assert Q(needed-1, B)+Q(2, B-1) < r and 2*n < B//10
        w, E = width_series(B, Q(13, 72) if J == 6 else Q(".04"), J)
        assert J*(r+E+Q(1, B)) < a and (J-1)*(r+E+Q(1, B)) < Q(".005")
        gamma = Q(B, B-1)
        eta = Q("4.06")/P+Q(600, B)
        g = Q(1, 4*P)+Q(3, P*P)+Q(433, B)
        assert Q("7.2")*gamma/(2*P)+Q(10, B)+gamma*(g+Q(108, B)) < eta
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
        width = w[-1]+r+2*eta+Q(30+3*36**2, B)
        print("profile row, weight", P, J, weight(36, gap, width, u))


def first_order():
    for v, eps in [(34, ".00635"), (35, ".00530"), (0, ".00575")]:
        eps = Q(eps)
        E = (Q(162, isqrt(2**v)) if v else Q(".000365"))+Q(70, B)
        assert TAU/8+E+Q(".00001")+Q(".0016")+Q(10, B) < eps/2
        assert eps/(4+eps)-E > eps/32
        assert Q(1, 192) > eps/4
        assert eps/32 > Q(10, B)
    # A centered triangle on a fixed argument over all time seams.
    assert Q(7, 16)-Q(".201")-Q("2.5")/16 > 0
    assert Q(16, 3*2**17)+Q(223, B) < Q(".00005")
    assert Q(322, B) < Q(".000003")
    assert Q(1, 6)+Q(".00007")+TAU/16+Q(6, B) < Q(".2")


def higher(k, w, rates, drops):
    eta = Q(0)
    assert 16*rates[0][5] >= T and 155*rates[1][11] >= T
    assert Q(".0005")/w[2] > Q(1, 30)
    assert Q(".0005")*32/(9*w[1]) > Q(1, 35)
    assert directed()[2] > Q(".57")
    assert Q(".57")/(2*Q("3.07"))-Q(".062") > Q(1, 35)
    levels = [(16, 65), (155, 171)] if k == 5 else [(16, 73), (35, 94), (30, 76)]
    for j, (K, num) in enumerate(levels, 3):
        V = Q("3.2")+Q("1.01")*(k-1-j)
        h = Q(num, 10**6)
        rate = (Q("1.011")*V/h+2000)/B
        delay = K*rate
        assert h >= Q(10000, B) and delay+Q(1, B) < Q(".001")
        assert rate+Q(3021, B) < Q(".01")
        eta += h+delay+rate+Q(3050, B)
    assert eta < Q(".0005")
    # The special signed line can use the same clock lemma with a global drop.
    h = Q(".04")
    rate = (Q("1.011")*Q("3.2")/h+2000)/B
    assert rate*28000+Q(1, 2**30) < Q(".01") and drops[k-4][30] <= 28000
    assert h+28001*rate+Q(3050, B)+Q(1, 2**30)+Q(".01") < Q(".25")
    for t, eps, a, o, u in [(35, ".00635", ".00525", ".401", 52),
                        (36, ".00530", ".00420", ".401", 56),
                        (36, ".00575", ".00453", ".38", 57)]:
        eps, e = Q(eps), Q(a)
        assert eta+e+TAU < eps and eta+e+Q(".00007")+TAU/4 < eps
        gap = Q(o)-eps-Q(".0005")-Q(2, B)
        width = 2*eps+Q(".0005")+Q(3*36**2+4, B)
        print("long row, weight", k, t, weight(t, gap, width, u))
    assert (1+Q(1, 32))**340 >= Q(7, 8)*2**15
    assert Q(7, 8)*(1+Q(16, 32)) > 1+Q(1, 2**15)
    assert 340+16+2 <= 360
    rho = TAU/32
    for j in range(3, k+1):
        v = Q(1, T//rates[j-3][15]+1) if j < 6 else Q(1, 360)
        assert TAU/8 >= Q(1, 2**15) and v >= Q(1, 1340)
        G = TAU*v/32
        h = TAU/4
        E = (Q("1.01")*(w[j-3]+h)/(h-Q(3, B))+64)/B
        assert E < G and Q(64, B) < G/2 and E < TAU/512
        assert (Q("1.01")*(w[j-3]+Q(".1"))/(h-Q(3, B))+64)/B < TAU/128
        assert TAU/8+rho+2*E+2*h < TAU
        assert v*TAU/(8+v*TAU) > 3*G
        assert 3*G*(1-Q(".0005")-rho)-Q(64, B)-G/8-E > G
        assert G > Q(2, B) and 2*G < TAU/64
        assert 150/v < B*TAU/16
    assert Q(1, 10)/(TAU/4) < 2**10
    assert Q(1, Q("2.1"))-Q(1, 8) > Q(1, 4)
    G = TAU/(32*1340)
    assert Q(32, Q(".00530"))+2 < B*TAU/16
    assert Q(70, B**2) < G/16 and Q(12, B**(k-1)) < G/16
    assert 16/rho*B**2+1 < (G/16)*B**(k-1)
    assert (100*k+5)*B < rho*B**k/4 and Q(6, B-1) < TAU/32
    assert Q(1, 6)+Q(".00635")+Q(10, B) < Q(".174")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    common()
    short()
    first_order()
    rates, drops = certificate()
    widths = area(rates)
    for k in (5, 6):
        higher(k, widths, rates, drops)
