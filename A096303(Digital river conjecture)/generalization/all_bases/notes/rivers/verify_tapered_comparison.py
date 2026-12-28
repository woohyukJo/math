"""Scalar ledger for the uniform comparison in TaperedComparison."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_central_costs import S, T, certificate, descent, directed
from verify_digit_profile import activation, first_hits, width_series
from verify_profile_transfer import constants

B = 2**42
PI = Q("3.14")
MICRO = 10**6
TAU = Q(250, MICRO)
# Step data for TransportCost. Each entry gives K and theta in millionths.
STEPS = {
    5: [(20, 6), (200, 14)],
    6: [(20, 8), (80, 12), (64, 8)],
}


def mean_errors():
    # Odd denominator and the smoothed complete sum.
    zeta = sum(Q(2**30, j*isqrt(j*2**60)) for j in range(1, 101))+Q(1, 5)
    assert Q(4, 3)*(1-Q(".353"))*zeta < Q("2.28")
    assert 8*Q(".353")**2 < 1
    for e, s in [(10, ".016"), (13, ".044"), (14, ".062"),
                 (15, ".088"), (17, ".175"), (18, ".243"), (19, ".341")]:
        s = Q(s)
        assert s/2+Q("2.28")*2**e/(PI**2*s*2**21) < s
    # Full-cycle lower thresholds at P <= 2**14.
    assert (1-Q(1, 4096))**(-4096) < Q(158, 58)
    for d, omega in [(".016", ".42"), (".044", ".37"), (".062", ".33")]:
        d, omega = Q(d), Q(omega)
        assert (1-(omega+d)/4096)**(-4096) < Q("1.58")/(1+d)
    assert Q(".37")-Q(9, 1024)-Q(1280, B) > Q(".36")
    assert Q(".33")-Q(9, 8192)-Q(1280, B) > Q(".328")
    assert Q(1, 2500)+Q(112*401, 2**21)+Q(6, 400) < Q(".038")
    assert Q(".42")-Q(".038")-Q(2, 400) > Q(".36")
    # Fixed argument on the protective strip.
    assert Q(".2")+Q(1, 2500) < Q(7, 16)-Q(".2")
    assert Q(112, 2**21)+Q(200, B) < Q(54, MICRO)


def weight(gap, width, u, top):
    assert gap > 0 and (1+gap*u/4096)**4096 > 1+Q(top, u)
    assert u >= 75 and u*width < Q(".475")
    return -(-u*width*10000//1)


def short_rows():
    hit = first_hits(B)
    for p, J, a, u in [(14, 6, Q(".287"), 110), (15, 6, Q(".2"), 155),
                       (17, 6, Q(".132"), 230), (18, 6, Q(".034"), 825),
                       (19, 6, Q(".04"), 720), (19, 5, Q(1, 96), 2650)]:
        P = 2**p
        r = Q(15, P)
        w, E = width_series(B, Q(".04") if J == 5 else Q(13, 72), J)
        for level in hit[:J-1]:
            needed, s, n = activation(B, level)
            assert Q(needed-1, B)+Q(2, B-1) < r and 2*n < B//10
        g, eta = constants(B, P)
        bottom = Q(1, 4*P)+Q(200, B)
        a1 = r-Q(2, B-1)
        assert bottom < a1/(2+a1)/4
        assert g < a1/(2+a1) and g < Q(".001")
        assert J*(r+E+Q(1, B)) < a
        assert (J-1)*(r+E+Q(1, B)) < Q(".005")
        assert Q(".13")+w[-1]+r+eta+Q(20, B) < Q(".14")
        assert Q(1, 6)+eta+Q(10, B) < Q(".17")
        gap = a-(J-1)*(r+E+Q(1, B))-r-eta-Q(9, P)-Q(1298, B)
        width = w[-1]+r+2*eta+Q(29, B)+Q(1, P)
        print("short row, upper exponent", p, J, weight(gap, width, u, 2**48))


def area(rates):
    # d1 >= .07 by integration on [9/16, 1].
    assert (1+(Q(7, 16)-Q(".07"))/4096)**4096 > 1+Q(7, 16)
    assert Q(".07")/2 > Q(1, 2**5) and 20*rates[0][5] >= T
    assert Q(".07")/4 > Q(1, 2**6) and 16*rates[0][6] >= T
    assert Q(".07")/(4*17*2) >= Q(1, 2**11) and 200*rates[1][11] >= T
    # Both nonzero signs the same for the first and second drops.
    assert Q(1, 7)-Q(1, 16) > Q(1, 80)
    assert Q(1, 12)-Q(1, 16) > Q(1, 80)
    assert directed()[2] > Q(1, 2) and directed()[3] > Q(3, 8)
    for i in (2, 3):
        w, cap = descent((13*S+71)//72, 5, i, Q(1, 250),
                         contraction = Q(9, 32), initial=Q(7, 4))
        assert cap <= (Q(1, 2) if i == 2 else Q(1, 5))
        ws = [Q(x, S) for x in w]
        assert ws[2] < Q(".0143") and ws[3] < Q(".00212") and ws[4] < Q(".000126")
        assert Q(".00025")/ws[2] > Q(1, 64)
        assert Q(".00025")*32/(9*ws[1]) > Q(1, 80)
    return ws


def transfers(k, rates, drops, w):
    eta = Q(0)
    for j, (K, num) in enumerate(STEPS[k], 3):
        V = Q("3.2")+Q("1.01")*(k-1-j)
        theta = Q(num, MICRO)
        E = (Q("1.006")*V/(3*theta)+1000)/B
        assert 3*theta >= Q(10000, B)
        assert E < Q(".02")*theta and E <= 7*theta/(8*V*K)
        assert Q(".003")+2*theta < Q(".004")
        eta += Q("6.02")*theta+Q(20, B)
    assert eta < Q(".00017")
    theta = Q(1, 4096)
    E = (Q("1.006")*Q("3.2")/(3*theta)+1000)/B
    assert E < 7*theta/(8*Q("3.2")*28000) and drops[k-4][30] <= 28000
    assert Q("1.003")*1250/1249 < Q("1.006")
    for t, alpha, eps, om, u in [(44, ".0025", ".00295", ".36", 76),
                                  (48, ".00155", ".00225", ".328", 92)]:
        e, eps = Q(alpha), Q(eps)
        assert e+eta+TAU < eps and e+eta+Q(".00009")+TAU/4 < eps
        d = Q(".00025")
        gap = Q(om)-eps-d-Q(2, B)
        width = d+2*eps+Q(3*48**2+2, B)
        print("long row, upper exponent", k, t, weight(gap, width, u, 2**t))
    rho = TAU/32
    for j in range(3, k+1):
        v = Q(1, T//rates[j-3][15]+1)
        assert v >= Q(1, 6200) and TAU/8 >= Q(1, 2**15)
        h = TAU/4
        E = (Q("1.003")*(w[j-3]+Q(".001"))/(h-Q(3, B))+150)/B
        G = v*TAU/32
        assert Q(150, B) < G/16 and E < G/2 and E < TAU/512
        assert 3*G*(1-Q(".00025")-rho)-3*G/16-E > G
        assert E+3*G/16 < TAU/64
        assert TAU/8+rho+2*E+2*h < TAU
        assert v*TAU/(8+v*TAU) > 3*G
        assert Q(".001")*v/(2+v/1000)-E > v/4000
    G = TAU/(32*6200)
    length = 10+Q(".001")/G+4000*6200
    assert Q(32, Q(".00225"))+2 < length < B*TAU/32
    assert Q(70, B) < G/16 and Q(12*B, B**k) < G/16
    assert (100*k+5)*B < rho*B**k/4
    assert 16/rho*B**2+1 < (G/16)*B**(k-1)
    assert Q(6, B-1) < TAU/32


def initial():
    assert Q(12, 8192)+Q(20000, B) < Q(".00155")
    assert Q(3, 8192) < Q(".000501")
    assert Q(1, 4*8192)+Q(200, B) < Q(".00016")
    eps, e = Q(".00225"), Q(".00016")+Q(70, B)
    assert e < eps/10 and eps/7-e > max(e, eps/32)
    assert TAU/8+eps/10+Q(".000501") < 2*eps/3
    assert Q(7, 16)-Q(1, 6)-Q(1, 4) >= Q(1, 48)
    assert Q(1, 192) > Q(".00295")/7
    assert Q(60, MICRO) > Q(54, MICRO)+Q(22, B)
    assert Q(5, MICRO) > Q(322, B)
    assert Q(1, 6)+Q(".00009")+TAU/16+Q(6, B) < Q(".2")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    z = (1-Q(".475")/4096)**(-4096)
    assert z+Q(".001") < 1+1/z
    assert (1+Q(75, 4096))**4096 > 1000
    mean_errors()
    initial()
    short_rows()
    rates, drops = certificate()
    widths = area(rates)
    for k in (5, 6):
        transfers(k, rates, drops, widths)
