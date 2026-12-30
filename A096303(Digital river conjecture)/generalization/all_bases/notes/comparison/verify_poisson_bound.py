"""Small exact inequalities used in OrbitAverages, independent of the scan."""
from fractions import Fraction as Q
from verify_crossing_potential import log_bounds
from verify_discounted_motion import reward

B = 1 << 22
N = 120
SIGMA = Q("1.5")
H = Q("3.57")
PI, HI = Q("3.14159"), Q("3.14160")


def signed_shifts():
    # Enlarging the slope from 3.57 to 3.75 in the Poisson density.
    u=Q(".18")/Q("1.5")
    assert 1+u+u*u < Q("1.07")**2
    assert Q("3.75")/Q("3.57") < Q("1.07")
    assert Q("5.4")/Q("5.1") < Q("1.07")
    limit=Q(".062")
    h=Q(1,6*2048)
    smoother=h/3+Q("5.4")*h*h
    assert Q("1.07")*limit < Q(".067")
    assert Q("3.181")+Q(".067") < Q("3.25")
    assert Q("4.75")+Q(".067")+Q(".5")+Q(8,B) < Q("5.4")
    assert 2*Q(".067")+smoother+Q(13,B)<Q(".16")
    # Tangent to the logarithmic mean at 1/14.
    lo,hi=log_bounds(Q(15))
    assert 1/lo-Q(14,15)/hi**2 < Q(".25")
    assert Q("2.14")*Q(196,15)/lo**2 < 4
    for z in (Q(0),limit):
        k=Q(".25")+4*z
        a=Q("2.14")*z
        val=1+3*a-k*(1+log_bounds((1+a)/k)[0])
        assert val+2*smoother+Q(48,B) < Q(".5")
    # Radii of the affine rotation and location of its replacement.
    lo=Q(".581")-log_bounds(Q("1.581"))[1]
    hi=Q(".582")-log_bounds(Q("1.582"))[0]
    l=1+1/Q(".582")
    def radius(n):
        return max(1/(l**n-1),(1-lo)/(Q("1.581")*l**(n-1)-1))
    eg=Q(".067")
    for k,ec in [(3,Q(".018")),(4,Q(".046"))]:
        assert radius(k)<Q(".1") and radius(k)+radius(2*k)+2*ec < lo
        assert Q(".5")-2*eg>Q(1,k)
        assert (hi+2*ec)*(1+2*eg)/4 < Q(".066")
    p=Q(".031408")+Q(".046")
    assert p<Q(".078") and Q(".5")+p+eg<Q(".85")
    assert Q(".0163")-Q(".046")-3*Q(".000370")-Q(52,B)>Q("-.031")
    assert Q("3.078")+Q(".016")+Q(3,B)<Q("3.18")
    assert Q("3.078")+Q(".5")+eg < Q("3.65")
    assert Q("3.65")*B/(B-1)<Q("3.72")
    assert Q("3.72")*3000/(2*2997) < Q("1.862")
    assert p+Q(".0205")+Q(20,B)<Q(".18")
    assert 128*(2*B-1)<2**31 and 1862*34*10**12<2**56
    # The circular gaps are unchanged by centering the whole clocks.
    for b in range(3,50):
        for ell in range(2,b):
            for n in (0,1,2,5):
                pts=sorted((j*b)%ell for j in range(2*n+1))
                gap=max(y-x for x,y in zip(pts,pts[1:]+[ell]))
                shifts={(i*b+j)%ell for i in range(-n,n+1) for j in range(gap)}
                assert len(shifts)==ell
    print("End displacements, signed shifts, drop and transfer bounds passed.",flush=True)


def check():
    signed_shifts()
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
