"""All label tests for the interval from 3*2**22 to 2**24."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_primitive_spectrum import B, ROOT, ROWS, K, PI, mean_bounds
from verify_crossing_potential import log_bounds
from verify_digit_profile import first_hits, activation
from verify_reward_shift import constant, average, psi, loss
from verify_three_digits import PL, PH, DL, DH, iterate
from verify_uniform_entrance import first

BETA = Q(B,B-1)
BASES = (192,193,194,200,216,240,256)
SIGMA = Q(".973")


def entrance(g,w,slope,extra,base,top):
    assert 300000*SIGMA<=base*w and SIGMA>=20*(w+extra)
    def log(t):
        return log_bounds(1+top*t/SIGMA)[1]
    assert 1+log(w+extra)<slope*SIGMA
    gap = SIGMA*g/w-log(w)
    assert gap>Q(".0032"),(base,top)
    return gap


def fast(p):
    # RewardShift with the estimates normalized by 1/ROOT.
    h=13
    assert Q(2,3)+Q(1,3*ROOT)<Q(".667")
    assert Q(B,B-h)<Q("1.001")
    tri = loss(B,3*constant(1)/ROOT,1/(104*PI)+Q("1.74")*h*Q("1.001")/ROOT
               +psi(Q(B,h*(B-1))))
    if p<4:
        return tri
    return min(tri,loss(B,1/(104*PI*p)+constant(p)/ROOT,average(BETA/p)))


def launch(k):
    t = first_hits(B,2,depth=19,initial_gain=lambda z,b:min(z,b//2)//(k+2))
    r = Q(124 if k==3 else 160,10**6)
    for level in t:
        need,_,n=activation(B,level)
        print("two-hit numerator",need,k)
        assert Q(need,B)+Q(2,B-1)<r and 2*n<B//10
    return r


def profile():
    assert 40*4096<=48*ROOT and 40**2*2**24<=48**2*B
    first()
    d = Q(".023")
    assert 1+PH-DL-(Q(".5")-d)<Q(".50")
    assert iterate(Q(1),2,Q("1.50"))>DH+Q(".165")
    assert iterate(Q(1),3,Q("1.50"))>DH+Q(".05")
    w2 = Q(".0225")/4+Q(23,B)
    assert 1+Q(".031408")+d-(Q(".5")-d)<Q(".58")
    inv = []
    for i in range(1,25):
        t=Q(i,24)
        m=Q(".58")+t
        if t<=Q(".165"):
            m=min(m,Q(1,2))
        if t<=Q(".05"):
            m=min(m,Q(1,3))
        inv.append(1/(1+m))
    x=Q(1)
    for _ in range(8):
        x=sum(max(0,min(Q(1,24),x-Q(i,24)))*s for i,s in enumerate(inv))-Q(45,B)
        assert x>0
    assert x>Q(".0225")+w2
    assert w2/9+Q(23,B)+Q(20,B)<Q(".01")
    r=launch(3)
    assert Q(".0018")>3*r+Q(46,B)
    assert Q(".031408")+d<Q(".055")
    return r


def transfer():
    assert Q("3.07")+Q(".5")+Q(".023")<Q("3.60")
    assert Q("3.60")*BETA<Q("3.62")
    assert Q("2.72")*ROOT/Q("3.62")>=2500
    assert Q("1.013")*5000/4997<Q("1.014")
    assert 14*15+15*Q("1.013")<230
    t = Q("1.014")*Q("3.62")/(2*Q("2.72"))
    assert Q("2.72")+BETA*4*t < Q("5.43")
    assert BETA*(4*460+711)+1<2600
    rate=t/ROOT+Q(460,B)
    assert 3*rate<Q(".003") and rate+Q(711,B)<Q(".001")
    assert Q(".055")+Q(".003")+Q(3,B)<Q(".07")
    assert 3*24**2//2+22*24+44+52<=1500 and 46+34<100


def spectral():
    r=profile()
    transfer()
    assert ROWS[0][0]==1 and ROWS[-1][1]==40
    assert all(p[1]==q[0] for p,q in zip(ROWS,ROWS[1:]))
    assert B%192==0 and BASES[0]==192 and BASES[-1]*B//192==2**24
    assert all(x<y for x,y in zip(BASES,BASES[1:]))
    fees=(27762,27762,27762,17930,12997,10345,7683,5677,4885,4468,4206,3882)
    for (p,hi,cap),numerator in zip(ROWS,fees,strict=True):
        fee=Q(numerator,10**6)
        assert fast(p)<fee
        d=mean_bounds(hi)[0]
        q=max(Q(".0163")-d,Q(".0018"))
        gaps=[]
        for i,j in zip(BASES,BASES[1:]):
            base,end=B*i//192,B*j//192
            angle=Q("1.91")/4096
            eta=1/(88*PI)+angle+Q(2860,base)
            eta+=(Q(cap,100)-angle*ROOT+Q("5.43"))/isqrt(base)
            assert Q(".055")+eta+Q(20,B)<Q(".18")
            g=Q(".5")+q-d-3*r-fee-eta-Q(100,B)
            w=r+2*eta+Q(1500,B)
            gaps.append(entrance(g,w,35,Q(".0225")/36,base,end))
        print("spectral",p,hi,-(-fee*10**6//1),min(gaps)*10**6//1)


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
    d = mean_bounds(high)[0]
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
    h=Q(".001")
    assert h*B/4>=3000 and Q("1.026")*6000/5997<Q("1.027")
    assert 14*16+15*Q("1.026")<260
    rate = (Q("1.027")*2/h+520)/B
    rho,gap = k*rate,rate+Q(801,B)
    assert rho<Q(".003") and gap<Q(".001")
    eta=a+h+BETA*(rho+gap)+Q(2,B)
    assert pmax+eta+Q(20,B)<Q(".18")
    fee = Q(3692 if p==40 else 3616,10**6)
    assert fast(p)<fee
    G = Q(".5163")-2*d-x-fee-eta-3*r-Q(120,B)
    W = r+2*eta+Q(1500,B)
    margin = entrance(G,W,Q(52,3),Q(".066")*3/55,B,2**24)
    print("matched",p,-(-fast(p)*10**6//1),margin*10**6//1)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert B==3*2**22 and K==88 and B-1>60*24**2
    assert 505*B<B**4//4 and 16*B**3+1<20*B**3
    spectral()
    rotated()
    matched(40,44)
    matched(44,48)
