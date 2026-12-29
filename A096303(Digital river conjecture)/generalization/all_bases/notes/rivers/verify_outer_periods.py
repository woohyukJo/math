"""Rational tests for OuterPeriods, with the modified weight at b=2**23."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_frequency_grid import PI
from verify_crossing_potential import log_bounds, partial
from verify_digit_profile import first_hits, activation
from verify_reward_shift import constant, average, loss
from verify_joined_windows import joined
from verify_three_digits import PL, PH, DL, DH, iterate

B = 2**23
ROOT = isqrt(B)

BETA = Q(B,B-1)
SIGMA = Q(".970")


LIMIT = SIGMA
Q0, J = 250000, 1700
H = sum(Q(1,i) for i in range(1,J+1))


def parameters():
    assert Q(3*24**2,2)+22*24+3<=1400
    assert 2**23-1>60*24**2
    assert log_bounds(1+Q(2**24,20))[1] < Q("13.65")
    assert Q("13.65")+1+LIMIT/15<15
    assert Q(20*15,16)==Q("18.75")>log_bounds(Q(Q0))[1]+4
    assert log_bounds(Q(Q0,4))[0]>2
    assert log_bounds(Q(2*J))[0]-H>Q(".01")
    assert 2*J/(1+H)>370
    scaled = (LIMIT+Q(2*J,Q0))/(1+H)
    assert scaled<Q(".11") and Q("1.4")*scaled+Q(6,Q0)<Q(".16")
    assert 1/partial(Q(18))<Q(1,10**6)
    assert Q(1,370)/(1-Q(1,10**6))+2/partial(Q(".70"))<1
    assert 1-Q(".16")+Q(1,3)>1+Q(1,10**6)
    assert LIMIT+Q(2,Q0)<1 and log_bounds(Q(3))[0]>1
    assert Q("18.75")-LIMIT-Q(2,Q0)>log_bounds(Q(Q0))[1]+1
    assert (1-Q(".02")/Q0)*(1+Q("2.02")/Q0)>1
    assert log_bounds(Q(8,3))[0]-Q(5,8)*log_bounds(Q(5,3))[1]>Q(".6615")
    assert Q(5,8)+Q(".6615")<log_bounds(Q(Q0))[0]+1


def margin(mu,second):
    a=1+log_bounds(Q(J))[0]+Q(".98")/Q0-Q(J,Q0)*(4+log_bounds(Q(Q0,J))[1])
    chord=Q(".6615")+Q(5,8)*mu-Q("2.02")/Q0
    lower=(a+mu+(H-1)*chord)/(2*H) if second else (a+mu)/(H+1)
    upper=LIMIT*(15+mu+Q(1400,Q0))/(15+LIMIT)
    upper+=Q(".70")*(mu+Q(2*J,Q0))/(1+H)+Q(5,2*Q0)
    return lower-upper


def entrance(g,w,slope,extra,base,top):
    assert 250000*SIGMA<=base*w and SIGMA>=20*(w+extra)
    def log(t):
        return log_bounds(1+top*t/SIGMA)[1]
    assert 1+log(w+extra)<slope*SIGMA
    gap = SIGMA*g/w-log(w)
    assert gap>Q('.1129')
    return gap


def launch(k):
    t = first_hits(B,2,depth=20,initial_gain=lambda z,b:min(z,b//2)//(k+2))
    r = Q(178 if k==3 else 228,10**6)
    for level in t:
        need,_,n=activation(B,level)
        print("two-hit numerator",need,k)
        assert Q(need,B)+Q(2,B-1)<r and 2*n<B//10
    return r


def mean_error(p):
    h = ROOT//(p-1)
    return Q(2*p,B)+(Q(1,h)+Q(p-1,ROOT)*(log_bounds(Q(h))[1]+Q(".81")+Q(1,30*h*h)))/PI


def rotated():
    # First descent at input F. Test s=.40, .16 and .05.
    x = 1-Q(".066")
    for s in (Q(".40"),Q(".16"),Q(".05")):
        y = log_bounds(1+x/Q("1.85"))[0]
        assert y>s
        x = Q(y*10**8//1,10**8)-Q(".066")
    # Integration discounts the first .05 at rate 1/4.
    assert Q(".05")/4+Q(".016")/3 < Q(3,11)*Q(".066")
    assert Q(".066")*3/11+Q(26,B)<Q(".019")
    t = Q(1)
    for _ in range(4):
        t = min(t*Q(3,4),2*t/3+Q(".05")/12,t/2+Q(".05")/12+Q(".16")/6,
                t/3+Q(".05")/12+Q(".56")/6)-Q(25,B)
    assert t>Q(".066")+Q(".019")
    assert Q(".066")*3/55+Q(52+20,B)<Q(".01")


def matched(p,high,k=5):
    d = mean_error(high)
    r=launch(k)
    a = Q(".5")/p+Q(20,B)
    x,y = Q("1.34")/p+Q(1000,B),Q("2.84")/p+Q(1000,B)
    assert 1+Q(1,p)+Q(500,B)<Q("1.026")
    for e,H,t in ((x,3,Q("1.27")),(y,6,Q("4.26"))):
        assert Q(H,2*p)+Q(1,4*p)+Q(3,p*p)+Q(600,B)<a+e
        assert t+e+Q("1.5")+d<H
    assert Q(1,4*p)+Q(3,p*p)+Q(133,B)<Q(1,p)
    u,v = Q(".581")-2*d, Q(".582")+2*d
    lo,hi = u-log_bounds(1+u)[1], min(Q(13,72),v-log_bounds(1+v)[0])
    factor = 1+(1-2*d)/v
    def rad(n):
        return max(1/(factor**n-1),(1-lo)/((1+u)*factor**(n-1)-1))
    assert rad(k)+rad(2*k)+2*x<lo and rad(k)<Q(".1")
    assert Q(".5")-d-2*y>Q(1,k)
    assert Q(1,6)+x+Q(".1")<Q(".5")-d and hi+2*x<Q(".5")
    assert (hi+2*x)*(1+2*d+2*y)/4<Q(".066")
    pmax = min(Q(1,6),Q(".031408")+d)+x
    assert pmax < Q(".172")
    assert Q(".5")+pmax+d+y<Q(".85")
    assert d+y<Q(".17")
    assert -Q(1,16)-x-3*r-Q(52,B)>Q("-.11")
    assert pmax+y+d<Q(".5")
    assert Q("3.18")+Q(".5")+d+y<Q("3.89")
    assert Q("3.89")*BETA<4
    h=Q(".00122")
    assert h*B/4>=2500 and Q("1.026")*5000/4997<Q("1.027")
    assert 14*16+15*Q("1.026")<260
    x0=1/(104*PI*p)+constant(p)/ROOT
    fee=Q(".00447")
    assert loss(B,x0,average(BETA/p))<fee
    gaps=[]
    for i,j in zip(BREAKS,BREAKS[1:]):
        base,top=B*i//32,B*j//32
        rate = (Q("1.027")*2/h+520)/base
        rho,gap = k*rate,rate+Q(801,base)
        assert rho<Q(".003") and gap<Q(".001")
        eta=a+h+BETA*(rho+gap)+Q(2,base)
        assert pmax+eta+Q(20,B)<Q(".18")
        G = Q(".5163")-2*d-x-fee-eta-3*r-Q(120,B)
        W = max(Q(".029"),r+2*eta+Q(1500,B))
        gaps.append(entrance(G,W,Q(52,3),Q(".066")*3/55,base,top))
    print("matched",p,-(-fee*10**6//1),min(gaps)*10**6//1)


def long_profile():
    # All sign data used here follow from a uniform affine error .0011.
    d=Q(".0011")
    x,y=Q(".581")-2*d,Q(".582")+2*d
    assert Q(".081")-d>PL and Q(".082")+d<PH
    assert x-log_bounds(1+x)[1]>DL and y-log_bounds(1+y)[0]<DH
    assert DH*(1+2*d)/4<Q(".0322")
    assert Q(".031408")+d<Q(".033")
    assert 1+PH-DL-(Q(".5")-d)<Q(".50")
    assert iterate(Q(1),2,Q("1.50"))>DH+Q(".165")
    assert iterate(Q(1),3,Q("1.50"))>DH+Q(".05")
    w2=Q(".0322")/4+Q(23,B)
    assert 1+Q(".033")-(Q(".5")-d)<Q(".54")
    inv=[]
    for i in range(1,25):
        t=Q(i,24)
        m=Q(".54")+t
        if t<=Q(".165"):
            m=min(m,Q(1,2))
        if t<=Q(".05"):
            m=min(m,Q(1,3))
        inv.append(1/(1+m))
    x=Q(1)
    for _ in range(6):
        x=sum(max(0,min(Q(1,24),x-Q(i,24)))*s for i,s in enumerate(inv))-Q(45,B)
        assert x>0
    assert x>Q(".0322")+w2
    assert w2/7+Q(23,B)+Q(20,B)<Q(".01")
    assert 1+PH-DL+Q(".106")<Q("1.5")-d
    factor=1+(1-2*d)/(PH+Q(".5")+d)
    for k,s,t in ((3,Q(".09"),Q(".106")),(6,Q(".01"),Q(".01"))):
        assert (factor**k-1)*s>1
        assert (PL+Q("1.5")-d)*t*factor**(k-1)>1+t-DL
    assert Q(".106")+Q(".01")<DL
    r=launch(3)
    assert Q(".0163")-d>3*r+Q(46,B)
    return r


def spectral():
    r=long_profile()
    assert joined(B)<Q(".0244")
    assert Q("3.07")+Q(".5")+Q(".0011")<Q("3.60")
    assert Q("3.60")*BETA<Q("3.62")
    assert Q("2.72")*ROOT/Q("3.62")>=2000
    assert Q("1.013")*4000/3997<Q("1.014")
    t = Q("1.014")*Q("3.62")/(2*Q("2.72"))
    assert Q("2.72")+BETA*4*t<Q("5.43")
    assert BETA*(4*460+711)+1<2600
    rate=t/ROOT+Q(460,B)
    assert 3*rate<Q(".003") and rate+Q(711,B)<Q(".001")
    assert Q(".055")+Q(".003")+Q(3,B)<Q(".07")
    gaps=[]
    for i,j in zip(BREAKS,BREAKS[1:]):
        base,top=B*i//32,B*j//32
        eta=Q(1,240)+(Q("32.74")+Q("5.43"))/isqrt(base)+Q(2860,base)
        assert Q(".055")+eta+Q(20,B)<Q(".18")
        g=Q(".5163")-Q(".0016")-Q(".0011")-3*r-Q(".0244")-eta-Q(100,B)
        w=max(Q(".029"),r+2*eta+Q(1500,B))
        gaps.append(entrance(g,w,27,Q(".0322")/28,base,top))
    print("index one or two",min(gaps)*10**6//1)


BREAKS=(32,33,34,36,40,44,48)
if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert 505*B<B**4//4 and 16*B**3+1<20*B**3
    assert BREAKS[0]==32 and BREAKS[-1]==48
    assert all(x<y for x,y in zip(BREAKS,BREAKS[1:]))
    parameters()
    for second,ends in ((False,(Q(0),Q(".520"))),(True,(Q(".520"),Q(1)))):
        for mu in ends:
            assert margin(mu,second)>Q(".0022")
    rotated()
    spectral()
    for lo,hi in ((40,41),(41,43),(43,48)):
        matched(lo,hi)
