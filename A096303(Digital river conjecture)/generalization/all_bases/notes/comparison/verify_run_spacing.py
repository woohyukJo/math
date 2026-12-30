"""Endpoint checks for RunSpacing. No moduli or phase lists are needed."""
from fractions import Fraction as Q
from math import isqrt
from verify_crossing_potential import log_bounds

BASE = 1 << 18
CAP = 1536
HIGH_CAP = 1500
RADII = ((61,287),(63,313),(64,340),(66,370),(70,405))


def velocity():
    # Check both indices on all six bands for the high representative.
    x = [Q(1,2),Q(17,30),Q(9,14),Q(41,62),Q(5,6),Q(53,62)]
    t = [Q(1,4),Q(1,3),Q(2,5),Q(1,2),Q(3,5),Q(2,3)]
    target = Q(5,96)+Q(1,256)
    for low,top in zip(x,t,strict=True):
        assert low-Q(4,3)*log_bounds(1+top)[1]-Q(1,16)>target
        assert low-1+Q(4,3)*log_bounds(1/top)[0]-Q(1,16)>target
    v = 1-Q(4,3)*log_bounds(Q(2))[1]
    assert v>target and v+Q(1,6)-Q(1,16)-Q(1,14)>target
    assert Q(5,72)-Q(1,8*144)>target
    assert Q(2,3)+Q(6,13)-Q(1,10)>1
    assert Q(5,4)-(1-log_bounds(Q(4,3))[1])*Q(4,3)<Q(".31")
    assert log_bounds(Q(8,3))[1]<1
    assert log_bounds(Q(5600,6))[1]<7
    # Potential loss using M <= .31 ell+2, ell<=5592.
    n=Q(".31")/HIGH_CAP+Q(25,BASE)
    rate = 1+Q(1,1)/(Q(".49")*(Q(".49")*BASE-1)*Q(".75"))
    end=1/(Q(".49")*BASE-1)**2/Q(".75")
    top=n*rate+end
    assert top<Q(".001")
    assert Q(".31")*rate/(1-top)<Q(".32")
    assert (25*rate+BASE*end)/(1-top)<28
    assert Q(BASE,BASE-1)*Q("1.5")+Q(".32")<Q("1.83")
    assert Q(BASE,BASE-1)*4+28<35


def bits():
    for lo,hi,k in [(1536,4096,15),(4096,17664,17)]:
        for p in [lo,hi]:
            assert (1-Q(5*p,4*2**k))/k>=Q(1,24)+Q(32,p)
    assert Q(1,24)+Q(32,17664)==Q(1,23)
    assert Q(1,24)+Q(32,CAP)==Q(1,16)
    x=Q(1)
    for _ in range(3):
        x=min(2*x/3,x/2+Q(1,48),x/3+Q(".675")/6)-Q(25,BASE)
    assert x>Q(".14")


def fraction(e):
    b=1<<e
    q=min(15000,b//256)
    j=(isqrt(6400*q)+q)//160
    assert 5<=j<=q//20
    n0=(2*b+CAP-1)//CAP
    sig=min(Q('.922'),Q(85+2*(e-18),100))
    H=sum(Q(1,i) for i in range(1,j+1))
    a=1+log_bounds(Q(j))[0]+Q(".98")/q-Q(j,q)*(4+log_bounds(Q(q,j))[1])
    assert sig<1-Q(2,q) and sig<(Q(".38")-Q(10,q))*(1+H)/Q("1.388")-Q(2*j,q)
    def lines(u):
        r=Q(".694")*(u+Q(2*j,q))/(1+H)+Q("4.5")/q
        d=Q(".6615")+5*u/8-Q("2.02")/q
        return (a+u)/(1+H)-r,(a+u+(H-1)*d)/(2*H)-r
    l=lines(Q(0))
    h=lines(Q(1))
    x=l[0]-l[1]
    y=h[1]-h[0]
    assert x>0 and y>0
    for u in [Q(0),x/(x+y),Q(1)]:
        E=max(lines(u))
        assert 0<E<14 and 14*E>sig*(14+u+Q(n0+3,q)-E)
    return q,sig


def test():
    bits()
    velocity()
    best=100
    for e,(u2,u3) in enumerate(RADII,18):
        B=1<<e
        q,sig=fraction(e)
        for b in [B,2*B]:
            for u in [Q(0),Q(1,CAP)]:
                v=Q(1,24)+32*u
                for h,mx,floor in [(11,Q(".14"),Q(23,24)*v-Q(1,256)),
                                   (8,Q(".181"),Q(".14"))]:
                    for t in [Q(0),floor/(h+1),mx/(h+1)]:
                        w=Q("5.72")*u+Q(u3,B)+Q(220,b)+t
                        n=max(Q(q),b*w/sig)
                        g=max(floor,(h+1)*t)-Q("4.19")*u-Q(u2+2*u3,B)-Q(195,b)+h*t
                        ln=log_bounds(1+n)[1]
                        assert ln+1+Q(1,14)<14
                        assert Q(14*b,15)/n>max(13,log_bounds(Q(q))[1]+4)
                        best=min(best,g-n*ln/b)
        print("Dyadic exponent, minimum weight size, fraction",e,q,sig)
    print("Smallest slack in billionths",best*10**9//1)
    assert best>Q(".0002128")
    # Additional interval at exponent 22. Bound N by the return count
    # there instead of the whole period, and keep the tangent at 1/16.
    assert Q(1,16) <= (1-Q(5*CAP,4*2**15))/15
    assert 2**23//HIGH_CAP <= 5592
    q,sig=fraction(22)
    assert (3*23**2+1)//2+22*23 == 1300 < (2**23+CAP-1)//CAP
    margin=1
    for b in [2**22,2**23]:
        for u in [Q(1,CAP),Q(1,HIGH_CAP)]:
            for h,mx,floor in [(11,Q(".14"),Q(23,24*16)-Q(1,256)),
                               (8,Q(".181"),Q(".14"))]:
                for t in [Q(0),floor/(h+1),mx/(h+1)]:
                    w=Q("4.72")*u+Q(405,2**22)+Q(1520,b)+t
                    n=max(Q(q),b*w/sig)
                    g=max(floor,(h+1)*t)-Q("4.19")*u-Q(880,2**22)-Q(195,b)+h*t
                    ln=log_bounds(1+n)[1]
                    assert ln+1+Q(1,14)<14
                    assert Q(14*b,15)/n>max(13,log_bounds(Q(q))[1]+4)
                    margin=min(margin,g-n*ln/b)
    assert margin>Q(".0059")
    print("Extra interval from 1500, slack in millionths",margin*10**6//1)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    test()
