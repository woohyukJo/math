"""Hand comparison with three retained digit levels. Scalar checks only."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_crossing_potential import log_bounds
from verify_harmonic_entrance import width
from verify_ordered_scan import RELATIVE, SHORT
from verify_digit_profile import first_hits, activation

BASE = 2**18
TOP = 2**22
F = 10**6
WEIGHTS = (
    (160,7,695), (256,9,741), (400,12,774), (512,14,790), (1000,22,824),
    (2000,36,850), (5000,71,874), (10000,123,888), (30000,301,905),
    (60000,550,914))
RADII = ((61,287),(63,313),(64,340),(66,370))

# The last three entries give radii for M_1 <= 1/4, 1/3 and 1/2.
CELLS = (
    (0,0,124,20,77,220),
    (40,0,154,15,52,176),
    (100,0,140,7,30,125),
    (100,140,160,8,33,140),
    (100,160,170,10,37,160),
    (100,170,176,10,39,170),
    (100,176,181,11,40,176),
)


def inverse():
    for d,x,y,u,v,w in CELLS:
        d,x,y,u,v,w=[Q(i,1000) for i in (d,x,y,u,v,w)]
        lower=max(0,Q(".081")-d,2*x-Q(".25"))
        upper=min(Q(1,6),Q(".082")+d)
        if d<Q(".10"):
            z=Q(".5")+upper+d
            assert z-log_bounds(1+z)[0]<=y
        ratio=(Q("1.5")+lower+d)/(Q(".5")+lower-d)
        m=Q("1.5")+upper+d
        for j,s in ((4,u),(3,v),(2,w)):
            if j==2 and s<=max(x,Q(".125")):
                continue
            assert log_bounds(1+(1+s-y)/(m*ratio**(j-1)))[0]>s, (d,y,j,s)
        base=Q(".5")+upper+d-x
        cells=[(u,Q(1,4)),(v,Q(1,3)),(w,Q(1,2))]
        for k in range(1,21):
            t=Q(k,20)
            if t>w:
                cells.append((t,min(base+t,Q(1) if t<=Q(".55") else Q(2))))
        assert all(t<a and h<=z for (t,h),(a,z) in zip(cells,cells[1:]))
        assert cells[-1][0]==1 and len(cells)+21<=45
        def inverse_time(z):
            total=lo=Q(0)
            for hi,h in cells:
                total+=max(0,min(z,hi)-lo)/(1+h)
                lo=hi
            return total
        nu=13 if not d else 12 if d<=Q(".04") else 11
        if nu==11:
            # The universal half-speed estimate holds up to the actual width.
            assert 4==Q(1,3)*(nu+1)
        else:
            assert y-inverse_time(y)<4*y/(nu+1)
            assert y<=w
        z=Q(1)
        for _ in range(3):
            z=inverse_time(z)-Q(45,BASE)
        assert z>y,(d,y,z)
    # For arbitrary means, use the three-cell test of InverseSeams.
    z=Q(1)
    for _ in range(2):
        z=min(z*2/3,z/2+Q(".125")/6,z/3+(Q(".125")+Q(".55"))/6)-Q(24,BASE)
    assert z>Q(".181")+Q(".061") and Q(".181")/3+Q(25,BASE)<Q(".061")


def common():
    assert 22**2*60<BASE-1 and 3*22**2//2+22*22==1210
    assert log_bounds(Q(1582,582))[1]<1<log_bounds(Q(1581,581))[0]
    assert Q(".5")+log_bounds(Q("1.581"))[0]>Q(".958")
    assert 2*log_bounds(Q(2))[1]<Q("1.39") and Q("1.39")*BASE/(BASE-1)<Q("1.4")
    for q,j,s in WEIGHTS:
        assert Q(s,1000)<width(q,j)
    for e,(r2,r3) in enumerate(RADII,18):
        b=1<<e
        levels=first_hits(b,2,depth=e-5,parts=32,
                          initial_gain=lambda z,h:h*z//(2*h+z))
        for level,r in zip(levels,(r2,r3),strict=True):
            need,_,n=activation(b,level,1)
            assert Q(need,b)+Q(2,b-1)<Q(r,b) and n*100<b
        assert Q(r2+2*r3+52,b)<Q(1,48)
        assert Q(1,16)+Q(r2+2*r3+52,b)<Q(".11")
        assert Q(70+2*r3+52,b)<Q(1,48)
    assert Q(".181")/9+Q(52+20,BASE)<Q(".021")
    assert Q(".94")-Q(".11")-Q(".05")*BASE/(BASE-1)>Q(".75")
    assert Q(".05")*44<3
    for d,cost in RELATIVE:
        p=min(Q(1,6),Q(".082")+Q(d,F))
        assert p+Q(cost,F)+Q(80,BASE)<Q(".18")
    assert Q(1,6)+Q("2.36")/320+Q(80,BASE)<Q(".18")
    assert (Q("3.5")+Q(".082"))*BASE/(BASE-1)<Q("3.60")
    assert (Q("3.5")+Q(1,6)+Q(".10"))*BASE/(BASE-1)<Q("3.80")
    assert (4+Q(1,6))*BASE/(BASE-1)<Q("4.2")
    rho=Q(".003")+Q(12,BASE)
    g=Q(".003")+rho+Q(22,BASE)
    assert g+11*rho<Q(".05")
    assert Q(".021")+rho/BASE**2<Q(".04")
    assert Q(2*36,BASE)+Q(".003")<Q(".0033")
    e=Q(".003")+Q(36,BASE)
    assert Q(".003")/(BASE-1)+e/(1-e)<Q(".0033")
    assert (Q(".003")+2*rho+Q(34,BASE))/(BASE-1)<Q(2,BASE)
    assert 405*BASE<BASE**3//4 and 16*BASE+1<20*BASE**2
    assert Q(22,BASE)+Q(".003")<Q(".004")
    assert Q("2.35")+Q("1.05")/320<Q("2.36")


@cache
def upper_log(n):
    return Q(-(-log_bounds(Q(n))[1]*F//1),F)


def test_segment(base,high,g,w,t0,t1,slope):
    # W(t)*log(1+high*W(t)/sigma) is convex, including the constant
    # part from the upper limit on lambda. Test the same q at both ends.
    for q,_,cap in reversed(WEIGHTS):
        sigma=Q(cap,1000)
        floor=sigma*q/base
        if sigma<=(upper_log(q)+4)*max(w+t1,floor):
            continue
        worst=100
        for t in (t0,t1):
            h=max(w+t,floor)
            slack=sigma*(g+slope*t)/h-upper_log(1-(-high*h//sigma))
            worst=min(worst,slack)
        if worst>0:
            return worst
    if t1-t0>Q(".0002"):
        mid=(t0+t1)/2
        return min(test_segment(base,high,g,w,t0,mid,slope),test_segment(base,high,g,w,mid,t1,slope))
    raise AssertionError((base,high,float(g),float(w),float(t0),float(t1),slope))


def cases(e,b):
    # kind, maximum eta, g_*/b+q_1-1 lower bound before adding nu*t,
    # coupling coefficient, seed, period ratio lower bound, optional bend.
    yield 'uniform',Q(".0152")+Q(60,b),Q(".5")-Q(".0152")-Q(".0033")-Q(".042"),13,Q(".124"),1,None
    for d,cost in RELATIVE:
        z=Q(cost,F)
        yield 'relative'+str(d),z+Q(60,b),Q(7,16)-Q(d,F)-z-Q(".0033"),(12 if d<=40000 else 11),(Q(".154") if d<=40000 else Q(".181")),1,None
    for p,d in SHORT:
        z=Q("2.36")/p+Q(60,b)
        h=Q(7,16)-Q(d,1000)
        loss=Q(".8")/p+Q(64,b)
        if h<Q(".181"):
            bend=(h-loss+Q("2.42")/p+Q(40,b))/9
        else:
            bend=None
        yield 'short'+str(p),z,h-loss,8,Q(".181"),p,bend
    p=6000
    v=Q(1,e+1)
    height=3*v/4+Q(".9")*v*v
    yield 'tail',Q("2.36")/p+Q(60,b),height-Q("2.42")/p-Q(40,b),8,Q(".181"),p,height/9


def thresholds():
    result={}
    for e,(r2,r3) in enumerate(RADII,18):
        B=1<<e
        r=Q(r3,B)
        N=(3*(e+1)**2+1)//2+22*(e+1)
        for i in range(16,32):
            b,end=i*B//16,(i+1)*B//16
            for name,eta,gain,nu,seed,p,bend in cases(e,b):
                g=gain-eta-Q(r2+2*r3,B)-Q(100,b)
                w=2*eta+r+min(Q(N,b),Q(1,p))+Q(100,b)
                extra=seed/(nu+1)
                t=extra if bend is None else bend
                gap=test_segment(b,end,g,w,Q(0),t,nu)
                if bend is not None:
                    assert 0<t<extra
                    gap=min(gap,test_segment(b,end,g-9*bend,w,bend,extra,17))
                prev,steps=result.get(name,(Q(100),0))
                result[name]=(min(gap,prev),steps+1+(bend is not None))
    for name,(g,n) in result.items():
        assert g>Q(".0087")
        print(name,n,'minimum slack in millionths',g*F//1)
    return result


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    inverse()
    common()
    thresholds()
