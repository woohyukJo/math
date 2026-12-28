"""Common scalar estimates for all radices in CentralComparison."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_central_costs import certificate, T
from verify_moving_frequency import divisor_estimate, scalar

B = 2**56
N = 2**30
# k, inverse accuracy, least P=b/period, omega, width, graph loss, weight exponent
ROWS = [
    (6, 24000, 2**24, Q(1, 128), Q(1, 150000), Q(1, 2**20), 4800),
    (6, 24000, 2**24, Q(1, 64), Q(1, 25000), Q(1, 2**20), 3000),
    (7, 6400, 2**24, Q(1, 32), Q(1, 30000), Q(1, 2**20), 1300),
    (7, 1300, 2**20, Q(".18"), Q(1, 30000), Q(".036"), 285),
    (7, 680, 2**15, Q(".326"), Q(1, 30000), Q(".036"), 150),
    (7, 680, 0, Q(".326"), Q(1, 30000), Q(".036"), 150),
]


def exp_upper(t):
    return (1-t/4096)**(-4096)


def common():
    assert 64*Q(".694") < 45
    assert 1/Q(".0002")/Q("3.14") < 1700
    assert (1+56*Q(".694"))/Q("3.14") < 13
    assert 27**40 > 10**40*B
    # Cauchy with the grid divisor bound reduced to k^1/2.
    for r, s, gap in ((2**20, Q(".05"), Q(".049")),
                      (2**24, Q(".20"), Q(".195"))):
        assert s/2+Q('2.8')*r/(Q("3.14")**2*s*2**28) < gap
    assert Q(1, 2)-Q(".049")-Q(1, 8) == Q(".326")
    assert Q(1, 2)-Q(".195")-Q(1, 8) == Q(".18")
    assert Q(1, 2**13)+Q(27*2**15, 2**28)*(2+56*Q(".694"))/3 < Q(".046")
    # 10*b**(1/40) <= 27 at the first endpoint.
    disc = Q(2, 9)*(2+56*Q(".694"))**2*27/2**28
    assert 450*disc+Q(6, 448) < Q(".031")
    assert Q(".031")+Q(2, 448) < Q(".036")
    assert Q(8, 2**24) < Q(1, 2**20)
    assert exp_upper(Q(".46"))+Q(".001") < 1+1/exp_upper(Q(".46"))
    assert Q(9000, 2**28)+Q(200, B) < Q(1, 680*41)
    assert Q(1, 5000)+Q(64*N, B)+Q("2.87")/(680*8) < Q(1, 680*2)
    assert Q(1, 2)-Q(1, 6)-Q(1, 4)-Q(".046") > Q(1, 32)


def check_row(row, rates, drops):
    k, inv, P, omega, d, loss, power = row
    eps = Q(1, inv)
    gap = omega-loss-d-eps-Q(2, B)
    # exp(power*gap) dominates the geometric series at every base in the interval.
    assert gap > 0 and (1+gap*power/4096)**4096 > 1+Q(2**64, power)
    alpha = power*(d+2*eps+Q(3*64**2+2, B))
    assert alpha < Q(".46")
    G = Q(1, 2**33)
    assert 4/G < B*eps/32
    assert Q(70, B) < G/16
    assert Q(8*32*inv, B**(k-4))+Q(1, B**(k-1)) < G/16
    n = {2: N, 3: 2**33}
    if k == 6:
        n.update({4: 2**34, 5: 9*2**31})
    else:
        n.update({4: 3*2**34, 5: 2**35, 6: 2**35})
    n[k] = 1
    if P:
        eta = Q(13, P)+Q(132*N, B)
        lowerr = Q(1, 4*P)+Q(24*N+110, B)
        assert lowerr < eps/100
    else:
        eta = eps/2
    assert eta < 9*eps/16
    peak = eta
    for j in range(3, k+1):
        dT = Q(n[j-1], B)
        E = Q("1.01")/n[j-1] if j < k else Q("1.08")/n[j-1]
        bound = Q("1.001") if j < k else Q("1.07")
        assert bound*(Q(1, n[j-1])+Q(1, B))+Q(100, B) < E
        assert E < eps/512
        assert 14*Q(n[j], B)+12*dT+Q(9,B) < Q(".01")
        hrate = G*(32 if j <= 4 else 4 if j == 5 else 1)
        assert rates[j-3][18 if k == 6 else 16]*eps >= 32*hrate*T
        assert E <= hrate/2
        local = eta+12*dT+Q(6, B)
        assert local <= 9*eps/16
        peak = max(peak, local)
        if j == k:
            break
        central = j == k-1
        V = Q("3.3") if central else Q("3.3")+Q("1.05")*(k-j)
        K = (5000 if k == 6 else 25000) if central else {3:110,4:1800,5:28000}[j]
        theta = Q("1.16")*V*K/n[j-1]
        r = theta+V*dT+Q(10, B)
        width = Q("1.02")*theta
        eta += (2*V*dT+(V*n[j]+20)/B+Q("3.02")*theta)
        assert r+width < Q(".001")
        assert E+theta < width and E < 7*theta/(8*V*K)
        assert eta < 9*eps/16
        peak = max(peak, eta)
        if central:
            node = 25 if k == 6 else 24
            assert theta/32 >= Q(1, 2**node)
            assert rates[j-3][node]*K >= T
            assert eps+2*theta < Q(".002")
            assert Q(1, 128)-Q(".002") > Q(1, 200)
            assert E < Q(7, 8*32*4*300000)
            assert theta < Q(".0001")
        else:
            assert theta/16 >= Q(1, 2**30) and drops[j-3][30] <= K
    return tuple(Q(-(-x*10000//1), 10000) for x in (alpha, peak/eps))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    common()
    divisor_estimate()
    scalar()
    rates, drops = certificate()
    for row in ROWS:
        print("upper bounds on the exponent and relative error", *check_row(row, rates, drops))
