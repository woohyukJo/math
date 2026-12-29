"""Rational bounds for LightLaunch."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_compact_entrance import ROWS, scalar as check_weights
from verify_three_levels import CELLS, upper_log
from verify_digit_profile import first_hits, activation
from verify_crossing_potential import log_bounds
from verify_shorter_scan import BASE, END, F, RELATIVE, SHORT, UNIFORM

RADII={
  (16,0):(23,121), (16,1):(25,136), (16,2):(27,151), (16,3):(58,240),
  (17,0):(24,132), (17,1):(26,147), (17,2):(28,167), (17,3):(59,260),
}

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
    z=min(z*2/3,z/2+Q(".125")/6,z/3+(Q(".125")+Q(".55"))/6)-Q(24,BASE)
    assert z>Q(".14")


def velocities():
    # Positive and negative integrals of f^2/(1-f) if p>=.15 and d<=.10.
    y,z=Q(".45"),Q(".6")+Q(1,6)
    pos=log_bounds(1/(1-y))[1]-y-y*y/2
    neg=log_bounds(1+z)[1]-z+z*z/2
    assert pos+neg<Q(".15")
    assert Q(1,6)+Q("2.36")/230+Q(80,BASE)<Q(".18")
    assert Q(".15")+Q(".025")+Q(80,BASE)<Q(".18")
    assert (Q("3.5")+Q(".082"))*BASE/(BASE-1)<Q("3.60")
    assert (Q("3.5")+Q(".15")+Q(".10"))*BASE/(BASE-1)<Q("3.80")
    assert (4+Q(1,6))*BASE/(BASE-1)<Q("4.2")
    assert Q("2.15")+Q(".95")/135<Q("2.16")
    assert Q("2.35")+Q("1.05")/230<Q("2.36")
    rho=Q(".004")+Q(12,BASE)
    g=Q(".004")+rho+Q(22,BASE)
    assert g+11*rho<Q(".06")
    assert Q(".181")/9+Q(52+10,BASE)<Q(".022")
    assert Q(".94")-Q(".11")-Q(".06")*BASE/(BASE-1)>Q(".75")
    assert Q(".06")*36<3
    assert Q(".022")+rho/BASE**2<Q(".04")
    x=Q(".004")
    err=x+Q(36,BASE)
    assert x/(BASE-1)+err/(1-err)<Q(".0047")
    assert (x+2*rho+Q(34,BASE))/(BASE-1)<Q(2,BASE)
    assert Q("1.39")*BASE/(BASE-1)<Q("1.4")
    assert 405*BASE<BASE**3//4 and 8*BASE<10*BASE**2
    assert max(52+20+2,52+20+8+4)<=85
    assert Q(".5")+log_bounds(Q("1.581"))[0]>Q(".958")


def hits():
    for key,(r2,r3) in RADII.items():
        e,k=key
        b=1<<e
        if k<3:
            d,p,a=((0,82,17),(40,122,13),(100,150,10))[k]
            assert Q(a,10)<=Q(1000-2*d,500+p+d)
            levels=first_hits(b,2,depth=e-3,parts=8,initial_gain=lambda x,y:a*x//10)
        else:
            levels=first_hits(b,2,depth=e-5,parts=32,initial_gain=lambda x,y:y*x//(2*y+x))
        for level,r in zip(levels,(r2,r3),strict=True):
            need,_,n=activation(b,level,1)
            assert Q(need,b)+Q(2,b-1)<Q(r,b) and n*100<b
        assert Q(r2+2*r3+52,b)<Q(1,48)
        assert Q(1,16)+Q(r2+2*r3+52,b)<Q(".11")


def test_segment(base,high,g,w,t0,t1,slope):
    # W(t)*log(1+high*W(t)/sigma) is convex, including the constant
    # part from the upper limit on lambda. Test the same q at both ends.
    for q,_,cap,_ in reversed(ROWS):
        sigma=Q(cap,1000)
        floor=sigma*q/base
        if sigma<15*max(w+t1,floor):
            continue
        worst=100
        for t in (t0,t1):
            h=max(w+t,floor)
            slack=sigma*(g+slope*t)/h-upper_log(1-(-high*h//sigma))
            worst=min(worst,slack)
        if worst>0:
            return worst
    if t1-t0>Q(".0001"):
        mid=(t0+t1)/2
        return min(test_segment(base,high,g,w,t0,mid,slope),test_segment(base,high,g,w,mid,t1,slope))
    raise AssertionError((base,high,float(g),float(w),float(t0),float(t1),slope))


def regime(d):
    if d==0:
        return 0,13,Q(".124")
    if d<=40:
        return 1,12,Q(".154")
    if d<=100:
        return 2,11,Q(".181")
    return 3,8,Q(".181")


def types(b):
    z=Q(UNIFORM,F)
    yield 'uniform',0,z+Q(60,b),Q(".5")-z-Q(".0047")-Q(".042"),1,None
    for d,cost in RELATIVE:
        z=Q(cost,F)
        gain=Q(".50")-min(Q(".042")+Q(d,F),Q(".0625"))-Q(d,F)-z-Q(".0047")
        yield 'relative',d//1000,z+Q(60,b),gain,1,None
    for p,d in SHORT:
        z=(Q("2.16") if d<=100 else Q("2.36"))/p+Q(60,b)
        h=Q(7,16)-Q(d,1000)
        loss=Q(".8")/p+Q(64,b)
        bend=(h-loss+Q("2.42")/p+Q(40,b))/9 if p>=448 and h<Q(".181") else None
        yield 'short',d,z,h-loss,p,bend


def measure(b,top,r2,r3,eta,gain,N,seed,nu,bend=None):
    g=gain-eta-r2-2*r3-Q(85,b)
    w=2*eta+r3+N+Q(85,b)
    x=seed/(nu+1)
    if bend is None:
        return test_segment(b,top,g,w,Q(0),x,nu)
    assert 0<bend<x and nu==8
    return min(test_segment(b,top,g,w,Q(0),bend,nu),
               test_segment(b,top,g-9*bend,w,bend,x,17))


def thresholds():
    out={}
    for e in (16,17):
        B=1<<e
        for i in range(16,32):
            b,end=i*B//16,(i+1)*B//16
            for kind,d,eta,gain,p,bend in types(b):
                j,nu,seed=regime(d)
                n2,n3=RADII[e,j]
                score=measure(b,end,Q(n2,B),Q(n3,B),eta,gain,
                              min(Q(49,b),Q(1,p)),seed,nu,bend)
                out[e,kind]=min(out.get((e,kind),100),score)
    print("Minimum endpoint gaps in millionths", {k:v*F//1 for k,v in out.items()})
    return out

def exact_first(alpha):
    l=len(alpha)
    mu=sum(alpha)/l
    lam=min(x+1-Q(j,l) for j,x in enumerate(alpha,1))-mu
    assert (l*mu).denominator==1
    knots=[Q(0),*(1-x for x in reversed(alpha)),Q(1)]
    cells=[(x,y,1/(1-mu+Q(i,l))) for i,(x,y) in enumerate(zip(knots,knots[1:]))]
    time=sum((y-x)*v for x,y,v in cells)
    assert time>1
    for x,y,v in cells:
        slope=v*v/(1+v)
        if time-slope*(y-x)<=1:
            p=x+(time-1)/slope
            assert x<=p<=y
            break
        time-=slope*(y-x)
    else:
        raise AssertionError("No unit time in the first period")
    d=sum((v-1)*max(Q(0),min(y,Q(1,2))-max(p,x)) for x,y,v in cells)
    q=p+1-d
    assert 0<p<=Q(1,6) and 0<d<Q(".181") and q>Q(15,16)
    return lam,p,d,q


def exceptional_gain(alpha,p):
    # Verify integral from p-z to 1+p-2z by its breakpoints.
    assert len(alpha)==16 and min(alpha)==Q(32767,65535)
    a,b=p-Q(1,2),1+p
    cuts=sorted({a,b}|{j-x for x in alpha for j in (0,1,2) if a<j-x<b})
    vals=[]
    for x,y in zip(cuts,cuts[1:]):
        f=sum(t-((x+y)/2+t)//1 for t in alpha)/16
        assert f<1
        vals.append((x,y,1/(1-f)))
    zgrid={Q(0),Q(1,2)}|{r for x in cuts for r in (p-x,(1+p-x)/2) if 0<=r<=Q(1,2)}
    for z in zgrid:
        start,end=p-z,1+p-2*z
        assert a<=start<end<=b
        assert sum(max(Q(0),min(y,end)-max(x,start))*v for x,y,v in vals)>=1
    for e in (16,17):
        b=1<<e
        levels=first_hits(b,2,depth=e-3,parts=8,initial_gain=lambda x,y:min(x,y//2))
        for level,r in zip(levels,RADII[e,2],strict=True):
            need,_,n=activation(b,level,1)
            assert Q(need,b)+Q(2,b-1)<Q(r,b) and 100*n<b


@cache
def ln_high(x):
    return log_bounds(x)[1] if x>=1 else -log_bounds(1/x)[0]


def lattice_data(alpha):
    # Formula (1) of LatticeJump at three exponents.
    l=len(alpha)
    p=sum(alpha)/l
    data=[]
    M=1-(-Q(3,5)*(l-1)//1)
    T=7-(-2*ln_high(max(Q(1),Q(M,6)))//1)
    A=M+T-1
    for c in (Q(3,4),Q(4,5),Q(1)):
        m=min(x+j-ln_high(p+Q(h,l)+j)/c
              for h,x in enumerate(alpha,1) for j in (-1,0,1,2) if p+Q(h,l)+j>0)
        data.append((min(Q(1,2),Q(m*10**8//1,10**8)),c))
    return l,A,data


def fast(info,b):
    l,A,data=info
    h=Q(".49")*b
    best=Q(0)
    for m,c in data:
        mu=m-Q(4*l+5,b-1)
        E=A*c/b+Q(A,h*(h-1))+1/(h-1)**2
        if mu>0 and E<1:
            best=max(best,mu-E/(c*(1-E)))
    assert best>0
    return best


def supplement(records):
    result={}
    for m,a,l in records:
        assert 1<=a<m<END-1 and m%2 and pow(2,l,m)==1
        for start in (a,m-a):
            alpha=sorted(Q(start*pow(2,i,m)%m,m)for i in range(l))
            assert len(set(alpha))==l
            lam,p,d,q=exact_first(alpha)
            special=(m==65535 and m-1 in [int(x*m)for x in alpha])
            if special:
                exceptional_gain(alpha,p)
            if l>100:
                assert p<=Q(".09") and d<=Q(".14")
                # Both limits at every jump of the centered fractional part.
                mean=sum(alpha)/l
                err=max(abs(mean-Q(1,2)+Q(j+v,l)-x)
                        for j,x in enumerate(alpha)for v in (0,1))
                assert err<Q(".15") and (Q("3.5") + p+err)*BASE/(BASE-1)<Q("3.80")
                method="period"
            else:
                info=lattice_data(alpha)
                method="special" if special else "lattice"
            nu=11 if d<=Q(".14") else 8
            for e in (16,17):
                B=1<<e
                b=1+((B+m-2)//m)*m
                if b>=2*B:
                    continue
                assert b>=B and b>=135*l
                r2,r3=RADII[e,2 if special else 3]
                fee=Q("2.16") if l>100 else Q("2.36")
                eta=(fee*l+60)/b
                assert p+eta+Q(20,b)<Q(".18")
                # For this modulus use the actual b for each admissible multiple.
                for base in range(b,2*B,m):
                    if l>100:
                        g0=lam-(Q(".8")*l+64)/base
                    else:
                        g0=fast(info,base)
                    eta=(fee*l+60)/base
                    gap=measure(base,base,Q(r2,B),Q(r3,B),eta,g0+q-1,
                                Q(min(49,l),base),d,nu)
                    count,marg=result.get(method,(0,Q(100)))
                    result[method]=(count+1,min(gap,marg))
    print("Additional profile tests and gaps in millionths", {k:(c,v*F//1)for k,(c,v)in result.items()})
    return result


def verify_profiles(records):
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert BASE==2**16 and END==2**18
    check_weights()
    inverse()
    velocities()
    hits()
    margins=thresholds()
    assert len(margins)==6 and min(margins.values())>Q(".0013")
    assert len(records)==96
    additional=supplement(records)
    assert {k:n for k,(n,v) in additional.items()}=={"lattice":1398,"period":164,"special":4}
    assert min(v for n,v in additional.values())>Q(".0029")


if __name__=="__main__":
    # For a quick standalone replay only. The full grid generates its own inputs.
    rows=(Path(__file__).parent/"short_fields_16.txt").read_bytes().splitlines()
    verify_profiles([tuple(map(int,l.split())) for l in rows])
