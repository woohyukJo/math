"""Widths, integral estimates and transfer costs for TransportComparison."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_central_costs import S, T, certificate, descent, directed

B = 2**48
TOP = 2**56
SCALE = 10**6
SEED = {5: Q(".03"), 6: Q(13, 72)}
# Each entry is V, K, theta in 10**(-8) units, and dyadic test exponent.
STEPS = {
    5: [("4.21", 90, 152, 24), ("3.2", 550, 284, 24)],
    6: [("5.22", 90, 187, 24), ("4.21", 1270, 567, 22),
        ("3.2", 3650, 730, 23)],
}
# k, epsilon in millionths, P lower bound. P=0 denotes the spectral estimate.
CASES = [(5, 45, 2**21), (6, 130, 2**21), (6, 225, 2**18),
         (6, 1200, 2**14), (6, 2050, 0)]


def tau(k):
    return Q(10 if k == 5 else 25, SCALE)


def width(a, k):
    w, cap = descent(-(-S*a//1), k-1, k-3, Q(1, 250))
    return [Q(x, S) for x in w], cap


def weight(eps, d, omega, loss, u):
    gap = omega-loss-d-eps-Q(2, B)
    assert gap > 0 and (1+gap*u/4096)**4096 > 1+TOP/u
    alpha = u*(d+2*eps+Q(3*56**2+2, B))
    assert alpha < Q(".475"), float(alpha)
    assert u >= 90
    return -(-alpha*10000//1)


def envelopes():
    # Omega from a high minimizing representative.
    for k in (5, 6):
        t = Q(1, 2**(k-1)-1)
        assert Q(1, k)-t-Q(1, 2*(k+1)) > Q(1, 24)
        assert Q(1, k*(k+1))-t > -Q(1, 12)
    assert 2**6-1 > 7*8
    z = (1-Q(".475")/4096)**(-4096)
    assert z+Q(".001") < 1+1/z
    assert (1+Q(90, 4096))**4096 > 1000
    assert Q(9, 2**21)+Q(1280, B) < Q(".000005")
    assert Q(9, 2**14)+Q(1280, B) < Q(".00056")
    # Subdivision of one real interval. There are no phase inputs.
    left = Q(0)
    for k, points, unit, eps in [
            (5, [100, 120, 150, 200, 250, 300], Q("32.4"), Q(".000045")),
            (6, [900, 1300, 1400, 1530, 1660, 1806], Q(34), Q(".000130"))]:
        maxima = []
        for z in points:
            omega = max(Q(1, 112), min(Q(1, 24), left), left-Q(1, 12))
            left = min(Q(z, 10000), SEED[k])
            w, _ = width(left, k)
            maxima.append(weight(eps, w[-1], omega, Q(".000005"), unit/omega))
        assert left == SEED[k]
        print("k, upper exponent in ten-thousandths", k, max(maxima))
    for P, s in ((2**18, Q(".095")), (2**21, Q(".267"))):
        assert s/2+Q("2.8")*P/(Q("3.14")**2*s*2**24) < s
    assert Q(".375")-Q(".095") == Q(".28")
    assert Q(".375")-Q(".267") == Q(".108")
    d = Q(".000822")
    for eps, omega, loss, u in [(225, ".108", ".00056", 333),
                                (1200, ".28", ".00056", 135),
                                (2050, ".396", ".020", 94)]:
        print("other width exponent", weight(Q(eps, SCALE), d, Q(omega), Q(loss), Q(u)))


def comparison(k, rates, drops):
    w, cap = width(SEED[k], k)
    assert w[-1] < Q(".000822")
    assert cap <= Q(1, 3)
    assert directed()[k-3]-cap > Q(1, 200)
    assert Q(1, 112)-Q(".004") > Q(1, 250)
    eta = Q(0)
    for j, (v, K, num, node) in enumerate(STEPS[k], 3):
        V, theta = Q(v), Q(num, 10**8)
        assert V == Q("3.2")+Q("1.01")*(k-1-j)
        assert theta <= Q(".0004")
        assert Q("2.02")*theta+Q(20, B) < Q(".001")
        h = 3*theta
        E = (Q("1.002")*V/h+1000)/B
        assert Q(10000, B) <= h <= Q(".05")
        assert E < Q(".02")*theta and E <= 7*theta/(8*V*K), (k, j)
        if j == k-1:
            assert theta/32 >= Q(1, 2**node)
            assert rates[j-3][node]*K >= T
            assert K > 250 and Q(".003")+2*theta < Q(".004")
        else:
            assert theta/16 >= Q(1, 2**node)
            assert drops[j-3][node] <= K
        eta += Q("6.02")*theta+Q(20, B)
    assert eta <= Q(27 if k == 5 else 90, SCALE)
    # Special point for the signed start.
    theta = Q(1, 4096)
    E = (Q("1.002")*Q("3.2")/(3*theta)+1000)/B
    assert theta/16 > Q(1, 2**30) and drops[k-4][30] <= 28000
    assert E < 7*theta/(8*Q("3.2")*28000) and E < Q(".02")*theta
    assert Q(".002") + Q("6.02")*theta + Q(20, B) < Q(".25")
    assert Q("2.02")*theta+Q(20, B) < Q(".001")
    return w, eta


def errors(k, n, P, eta):
    eps, t = Q(n, SCALE), tau(k)
    if P:
        e = Q(12, P)+Q(20000, B)
        s = Q(3, P)
        E = Q(1, 4*P)+Q(200, B)
    else:
        e = Q(".00170")
        s = Q(1, 2500)+Q(2, B)
        E = Q(1020, 2**24)+Q(200, B)
    assert (e+eta)*SCALE <= {45: 32, 130: 96, 225: 136, 1200: 822, 2050: 1790}[n]
    assert e+eta+t < eps, (k, n, float(e+eta+t))
    assert e+eta+Q(".08")*eps+t/4 < eps
    assert E < Q(".03")*eps and s < eps/4
    assert eps/28 > E+Q(70, B)
    assert Q(".063")*eps > 2*E+Q(22, B)
    assert Q(".005")*eps > Q(2*150+22, B)
    assert t/16+Q(".08")*eps+s+Q(6, B) < 3*eps/4
    assert t/8+eps/16+s < 2*eps/3
    assert eps/7-E-Q(70, B) > eps/32
    assert E + Q(70, B) < eps/16 and E < eps/8
    assert Q(".002")*eps > Q(10, B)
    print("order, accuracy, shift rounded up in millionths", k, n, -(-(e+eta)*SCALE//1))


def climb(k, w, rates):
    t = tau(k)
    node = 20 if k == 5 else 19
    assert t/8 >= Q(1, 2**node)
    last = 2600 if k == 5 else 13000
    rho = t/32
    h = t/4
    for j in range(3, k+1):
        v = Q(1, T//rates[j-3][node]+1)
        assert v >= Q(1, last)
        G = v*t/32
        # Zero interval and one-sided local estimates, both ascent stages.
        L = w[j-3]+Q(".001")
        E = (Q("1.001")*L/(h-Q(3, B))+150)/B
        assert E < G/2, (k, j, float(E/G))
        assert Q(150, B) < G/16
        assert E < t/512
        assert t/8+rho+2*E+h+t/4 < t
        assert h > Q(3, B)
        assert w[j-3]+t/4 < 1
        assert Q(1, 1000) >= t/4
        assert v*t/(8+v*t) > 3*G
        assert Q(1, 1000)*v/(2+v/1000)-E > v/4000
        assert 3*G*(1-Q(".000822")-rho)-3*G/16-E > G
        assert E + 3*G/16 < t/64
    G = t/(32*last)
    length = 10+Q(".001")/G+4000*last
    assert length < B*t/32
    assert Q(32, Q(".000045"))+2 < length
    assert Q(70, B) < G/16
    assert Q(12*B, B**k) < G/16
    assert (100*k+5)*B < rho*B**k/4
    assert 16/rho*B**2+1 < (G/16)*B**(k-1)
    assert 8/rho*B**2*2*B < B**7
    assert Q(6, B-1) < t/32
    print("order, common lower gain, period bound", k, G, -(-length//1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    envelopes()
    speeds, drops = certificate()
    for k in SEED:
        widths, extra = comparison(k, speeds, drops)
        climb(k, widths, speeds)
        for j, n, P in CASES:
            if j == k:
                errors(k, n, P, extra)
