"""Rational checks for CyclicPrefix. Run with Python assertions enabled."""
from fractions import Fraction as Q
from verify_crossing_potential import log_bounds


def binary_bound(t):
    a, h = t.numerator, t.denominator
    one = sum(Q(1+k*a//h, 2**(k+1)) for k in range(1,h+1))
    return (one+Q(a, 2**(h+1)))/(1-Q(1,2**h))


def columns():
    left = Q(1,2)
    for t,value in ((Q(1,4), Q(17,30)), (Q(1,3), Q(9,14)),
                    (Q(2,5), Q(41,62)), (Q(1,2), Q(5,6)),
                    (Q(3,5), Q(53,62)), (Q(2,3), Q(13,14))):
        assert binary_bound(t)==value
        assert left-log_bounds(1+t)[1] > Q(1,4)
        assert left-1+log_bounds(1/t)[0] > Q(1,4)
        assert left-Q(5,4)*log_bounds(1+t)[1] > Q(".09")+Q(1,16)
        left = value
    # At t=1-1/k the first k numerators are 1,...,k.
    for k in range(3,33):
        assert 1-binary_bound(Q(k-1,k))==Q(1,2*(2**k-1))
    assert Q(4**2,2*(2**3-1))==Q(8,7) < Q(5,4)
    assert Q(13**2,2*(2**12-1)) < Q(1,10)
    assert Q(5,4)**2 < 2  # decreasing ratio for k>=3


def margins():
    log2 = log_bounds(Q(2))[1]
    cap = Q(".09")
    v = Q(".07")
    target = 3*v/4+Q(".9")*v*v
    assert target < cap
    assert 1-5*log2/4 > cap
    assert Q(5,32)-Q(1,16)>cap
    assert Q(5,8)+Q(1,2)*Q(8,9)>1
    assert Q(3,32)>cap
    assert Q(13,14)-log2 > Q(1,6)
    assert 1-5*log2/4-Q(1,14)+Q(1,32) > cap
    assert 1-5*log2/4-Q(1,30)>cap
    assert Q(5,8)+Q(1,2)*Q(3,4)==1
    assert Q(1,2)-Q(1,4)*Q(8,7)>0
    assert Q(3,4*12)-Q(1,7*12**2)>target


def movement():
    b,p = 2**16,448
    assert Q(5,4)*(1-log_bounds(Q(5,4))[1])-1>Q("-.03")
    assert Q(1,24)-Q(1,2**16-1)>Q(".04")
    assert (Q("1.8")/p+Q(4,b))*Q(b,b-1)<Q(".01")
    assert 2+Q(5,2)*(log_bounds(Q(5,2))[1]-1)<Q("1.8")
    assert log_bounds(Q(3))[0]>1 and log_bounds(Q(2))[1]<1
    m = Q(".6")*Q(2**24,p)+2
    assert 2+7+2*log_bounds(m/6)[1] < 30
    assert 1/(Q(".49")-Q(1,b))**2*Q(5,4)<6
    a = Q(".6")/p+Q(30,b)
    # E/c <= ratio*a, since 6/b**2 <= a/(5*b).
    ratio = 1+Q(31,5*b)
    assert ratio/(1-ratio*a)<Q(61,60)
    assert 30*Q(61,60)<32
    assert Q("1.8")*Q(b,b-1)+Q(".61")<Q("2.42")
    assert 4*Q(b,b-1)+32<40


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    columns()
    margins()
    movement()
    print("Six prefix bounds, the tail estimates and moving costs passed.")
