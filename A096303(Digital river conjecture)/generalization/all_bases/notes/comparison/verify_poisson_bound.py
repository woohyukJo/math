"""Small exact inequalities used in OrbitAverages, independent of the scan."""
from fractions import Fraction as Q
from verify_crossing_potential import log_bounds
from verify_discounted_motion import reward

B = 1 << 22
N = 120
SIGMA = Q("1.5")
H = Q("3.57")
PI, HI = Q("3.14159"), Q("3.14160")


def check():
    reward()
    assert SIGMA == Q(150, 100) and H == Q(357, 100)
    assert Q("1.011")/PI < Q(29, 90)
    assert Q(2)/PI < Q(2000, 3141)
    a = 2*(H/SIGMA+1)**2*Q(".06")**2/8
    assert 1/(1-max(a, 2*Q(".10")**2/(8*SIGMA**2))) < Q("1.011")
    assert 56 < 3*2048 and 2*N*SIGMA < 6*2048/HI
    assert H/SIGMA < 4
    assert H/(4*SIGMA)==Q(".595")
    assert (1+H/(2*SIGMA+H))/(4*SIGMA)==Q(676,2628)
    assert 56*120*4 < B
    w = wl = Q(0)
    for k in range(1,N):
        x = Q(k,N)
        y = (1+x*(1-x)/4-x**3)/k
        w += y/PI
        wl += y*log_bounds(Q(k))[0]/HI
    assert w < Q("1.6411") and wl > Q("3.2834")
    assert log_bounds(Q(2))[1] < Q(".693148")
    # PrimitiveReward with the denominator gain retained.
    assert (Q("1.5")+log_bounds(200/PI)[1])/PI < Q("1.8")
    assert Q("3.60")/PI < Q("1.146")
    assert Q(1,1800) < Q(".000556")
    E = Q(".00525")+(10+log_bounds(Q(B))[1])/B
    assert Q(B,B-1)+1/(1-E) < Q("2.01")
    assert (10+log_bounds(Q(B))[1])/(B*(1-E)) < Q(".000007")
    # Reflected windows transfer with the larger constant.
    assert Q("1.035")*3072/3069 < Q("1.037")
    assert 14*15+15*Q("1.037") < 230
    V, h = Q("3.62"), Q("2.72")
    assert 2048*h/V >= 1536
    slope = Q("1.037")*V/(2*h)
    gamma = Q(B, B-1)
    assert 3*(slope/2048+Q(460,B)) < Q(".003")
    assert slope/2048+Q(1171,B) < Q(".001")
    assert h+gamma*4*slope < Q("5.50")
    assert gamma*(4*460+711)+1 < 2600
    assert Q(".032")+Q(".0205")+Q(20,B) < Q(".18")
    assert Q(".066")*3/55 == Q(".0036")
    assert 1+log_bounds(1+Q(2*B,20))[1] < Q(52,3)*Q(".963")
    print("Poisson quadrature, zero mode, reward and entry constants passed.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
