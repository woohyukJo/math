"""A common certificate for IntegratedComparison, with no radix-by-radix loop."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_eight_rotations import S, certify
from verify_velocity_bounds import S as T, positive_counts
from verify_folded_weights import estimates, upper
from verify_descent_grid import bounds


B = 2**64
G = Q(1, 2**35)
# k, inverse accuracy, least b/period (zero uses the smoothed estimate),
# least omega, majorant on d at that least omega, fast allowance.
ROWS = [
    (6, 46000, 3*2**20, Q(1, 160), Q(1, 160*900), Q(1, 2**17)),
    (6, 46000, 3*2**20, Q(1, 96), Q(1, 96*320), Q(1, 2**17)),
    (7, 10000, 2**21, Q(1, 32), Q(3, 32*2048), Q(1, 2**17)),
    (7, 2200, 2**18, Q(".14"), Q(1, 8192), Q(".012")),
    (7, 840, 50000, Q(".345"), Q(1, 8192), Q(".012")),
    (7, 640, 20000, Q(".43"), Q(1, 8192), Q(".012")),
    (7, 640, 0, Q(".43"), Q(1, 8192), Q(".012")),
]


def cases(row, rates, drops):
    k, a, cut, omega, d, loss = row
    eps = Q(1, a)
    ratio = 56*(d+2*eps+Q(3*80**2+2, B))/(omega-loss-d-eps-Q(2, B))
    assert 0 < ratio < Q(".46")
    assert Q(2, 3)+Q(1, 8192)+eps+Q(10, B) < Q(".68")
    n = {2: 5*2**34, 3: 2**38, 4: 2**40, k-1: 2**37, k: 2**37}
    if k == 7:
        n[5] = 2**43
    radius = 19 if k == 6 else 17
    assert eps/8 >= Q(1, 2**radius)
    assert all(Q(z[radius], T) >= 32*G/eps for z in rates[:k-2])
    if cut:
        e = Q(12, cut)+Q(32*n[2]+12, B)
        E = Q(1, 4*cut)+Q(24*n[2]+110, B)
        eta = Q(13, cut)+Q(132*n[2], B)
    else:
        e = upper()+Q(32*n[2]+12, B)
        E = Q(24*n[2]+110, B)+Q(1, 3*2**16)+Q(12, 2**32)
        eta = Q(".00066")
    assert e+4*E <= eta < 9*eps/16
    assert E < eps/90 and 3*E < Q(".001")
    assert E+Q(86, B) < eps/64
    assert 2*E+Q(22, B) < 3*eps/64
    for j in range(3, k+1):
        V = 10
        dt = Q(n[j-1], B)
        e = eta+14*Q(n[j], B)+12*dt
        E = Q("1.01")/n[j-1]
        assert Q("1.001")*(Q(1, n[j-1])+Q(1, B))+Q(100, B) < E
        assert E < G/2 and e < 9*eps/16
        assert 2*E+Q(22, B) < eps/128
        assert 14*Q(n[j], B)+12*dt+Q(9, B) < Q(".1")
        if j < k:
            K = [120, 2400, 65536, 3000000][j-3]
            power = [32, 28, 24, 22][j-3]
            theta = Q(14*K, n[j-1])
            r = theta+V*dt+Q(10, B)
            eta = e+r+3*theta
            assert drops[j-3][power] <= K
            assert theta/8 >= Q(1, 2**power)
            assert E < 3*theta/(4*V*K) and E < theta
            assert r+2*theta < Q(".001") and eta < 9*eps/16
    assert 4/G < B*eps/32 and Q(86, B) < G/16
    assert (100*k+5)*B < eps*B**k/128
    assert 8*32*a*B**3+1 < G*B**(k-1)/16 and Q(12*B, B**k) < G/16
    return Q(-(-ratio*10000//1), 10000), Q(-(-e/eps*10000//1), 10000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert 2700*certify(S//32)[4] < S//32
    assert 960*certify(S//16)[4] < S//16
    z = certify()
    assert 2048*z[5] < z[0] and z[5]*8192 < S
    assert 80*Q(".694") < 56
    power = (1-Q(".46")/4096)**(-4096)
    assert power+Q(".001") < 1+1/power
    estimates()
    rates, drops = positive_counts(), bounds()
    for i, row in enumerate(ROWS):
        print(i+1, "exponent and final relative argument error", *cases(row, rates, drops))
