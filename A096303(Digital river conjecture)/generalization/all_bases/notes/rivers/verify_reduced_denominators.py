"""Rational entrance tests for ReducedDenominators. Use with assertions enabled."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_crossing_potential import log_bounds
from verify_digit_profile import first_hits, activation
from verify_frequency_grid import PI
from verify_aligned_entrance import cosine
from verify_coherent_spectrum import ROWS, mean_bounds
from verify_coupled_range import permission
from verify_reward_shift import constant, average, psi, loss
from verify_uniform_entrance import first
from verify_three_digits import PH, DL, DH, iterate

B = 2**22
T = 22  # Length of the binary words in the frequency estimate only.
N = 1392
ROOT = 4096
BETA = Q(B,B-1)
RADII = (17,96,538)
MATCH = ((48,50,4),(50,56,4),(56,64,4),(64,80,5),(80,100,5),
         (100,128,5),(128,180,5),(180,256,6),(256,320,6))
MEAN = (320,410,600,900,1200,1500)
COSINE = (1500,2000,2600,3000)
WORDS = ((3000,3500,15,50),(3500,None,0,0))
BREAKS = (16,17,18,20,23,28,34,41,50,58,64)


def mean_error(high):
    h = (2*ROOT+high-1)//(2*(high-1))
    assert h>=1
    return Q(2*high,B)+(Q(1,h)+Q(high-1,ROOT)*(
        log_bounds(Q(h))[1]+Q(".81")+Q(1,30*h*h)))/PI


PARAM = {"spectral": (100000,833,Q(".919")),
         "matched": (30000,301,Q(".905")),
         "direct": (10000,123,Q(".888"))}


def entrance(g,w,slope,extra,base,top,kind):
    q,j,sigma = PARAM[kind]
    assert sigma<permission(q,j)
    assert q*sigma<=base*w
    assert sigma/(w+extra)>log_bounds(Q(q))[1]+4
    def log(t):
        return log_bounds(1+top*t/sigma)[1]
    assert 1+log(w+extra)<slope*sigma
    gap = sigma*g/w-log(w)
    assert gap>Q(".176")
    return gap


def count(p,high,k,n):
    if high is None:
        return Q(1,T)
    x,y,z = Q(1),Q(0),Q(0)
    t = Q(1,k)
    for _ in range(T):
        x,y,z = x+t*y+t*t*z,x,y+z
    assert (x+y+z)**1000 < Q(B,high)**1000*t**(T*n)
    return Q(n,1000)


def direct():
    levels = first_hits(B,3,depth=17,parts=32,
                        initial_gain=lambda u,b: b*u//(2*b+u))
    for level,a in zip(levels,RADII,strict=True):
        need,_,n = activation(B,level,1)
        assert Q(need,B)+Q(2,B-1)<Q(a,10**6) and n<B//100
        print("one-hit numerator",need)
    r = Q(RADII[-1],10**6)
    reductions = Q(sum(RADII),10**6)
    assert Q(1,48)>reductions+r+Q(3*25,B)
    assert Q(1,16)+reductions+r+Q(3*25,B)<Q(".11")
    assert Q(".96")-Q(".11")-BETA*Q(".02")>Q(".75")
    extra = Q(13,72*36)
    assert Q(50,B)+extra+Q(20,B)<Q(".01")
    assert MATCH[-1][1]==MEAN[0] and MEAN[-1]==COSINE[0]
    assert WORDS[0][0]==COSINE[-1] and WORDS[-1][1] is None
    assert all(a[1]==b[0] for a,b in zip(WORDS,WORDS[1:]))
    rows = []
    for p,high in zip(MEAN,MEAN[1:]):
        rows.append((p,Q(7,16)-mean_error(high)-Q(".8")/p-Q(64,B)))
    cosine()
    for p,high in zip(COSINE,COSINE[1:]):
        z = Q(7,33)*(1-Q(high,ROOT))
        assert z>0
        rows.append((p,min(Q(".09"),3*z/4+z*z/2)-Q("2.42")/p-Q(40,B)))
    for p,high,k,n in WORDS:
        v = count(p,high,k,n)
        assert 0<v<=Q(".07")
        rows.append((p,3*v/4+Q(".9")*v*v-Q("2.42")/p-Q(40,B)))
    for p,L in rows:
        eta = Q("2.85")/p+Q(600,B)
        height = Q(1,4*p)+Q(3,p*p)+Q(433,B)
        assert height<Q(".001")
        assert Q("5.17")*BETA/(2*p)+Q(10,B)+BETA*(height+Q(108,B))<eta
        assert Q(1,6)+eta+Q(20,B)<Q(".18")
        g = L-r-reductions-eta-Q(120,B)
        w = r+2*eta+Q(1500,B)
        gap = entrance(g,w,35,extra,B,2*B,"direct")
        print("direct",p,gap*10**6//1)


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


@cache
def radius(k):
    r=Q({4:370,5:414,6:460}[k],10**6)
    for level in first_hits(B,2,depth=19,initial_gain=lambda u,b:min(u,b//2)//(k+2)):
        need,_,n=activation(B,level)
        assert Q(need,B)+Q(2,B-1)<r and 2*n<B//10
    return r


def matched(p,high,k):
    d = mean_error(high)
    r = radius(k)
    a = Q(".5")/p+Q(20,B)
    x,y = Q("1.32")/p+Q(1000,B),Q("2.82")/p+Q(1000,B)
    assert 1+Q(1,p)+Q(500,B)<Q("1.022")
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
    penalty = Q(".6") if d<=Q(".08") else Q(".8")
    if penalty==Q(".6"):
        assert Q(".5")-d-Q(".34")/p>Q(".40")
    beta = penalty/p+Q(64,B)
    intervals = ((4,5,1570),(5,6,1400),(6,8,1280)) if p<=50 else ((4,8,1900),)
    for l,h,num in intervals:
        base,top = l*B//4,h*B//4
        z = Q(num,10**6)
        rate = (Q("1.024")*2/z+520)/base
        rho,gap = k*rate,rate+Q(801,base)
        assert rho<Q(".003") and gap<Q(".001") and z*base>=4*1500
        eta=a+z+BETA*(rho+gap)+Q(2,base)
        assert pmax+eta+Q(20,B)<Q(".18")
        G = max(Q(".5163")-2*d,Q(".4375")-d)-x-beta-eta-3*r-Q(120,B)
        W = r+2*eta+Q(1500,B)
        slack = entrance(G,W,Q(52,3),Q(".066")*3/55,base,top,"matched")
        print("matched",p,base,slack*10**6//1)


def charge(p):
    h = 13
    assert Q(2,3)+Q(ROOT,3*B)<Q(".667") and Q(B,B-h)<Q("1.001")
    tri = loss(B,3*constant(1)/ROOT,1/(104*PI)+Q("1.74")*h*Q("1.001")/ROOT
               +psi(Q(B,h*(B-1))))
    if p<4:
        return tri
    return min(tri,loss(B,1/(104*PI*p)+constant(p)/ROOT,average(BETA/p)))


def profile():
    r = Q(".000322")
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
    levels=first_hits(B,2,depth=19,initial_gain=lambda z,b:min(z,b//2)//5)
    for level,limit in zip(levels,(165,1341),strict=True):
        need,_,n=activation(B,level)
        assert need<=limit and Q(need,B)+Q(2,B-1)<r and 2*n<B//10
    assert Q(".0018")>3*r+Q(46,B)
    assert Q(".031408")+d<Q(".055")
    return r


def transfer():
    assert Q("3.07")+Q(".5")+Q(".023")<Q("3.60")
    assert Q("3.60")*BETA<Q("3.62")
    assert Q("2.72")*isqrt(B)/Q("3.62")>=1536
    assert Q("1.012")*3072/3069<Q("1.013")
    assert 14*15+15*Q("1.012")<230
    t = Q("1.013")*Q("3.62")/(2*Q("2.72"))
    assert Q("2.72")+BETA*4*t < Q("5.44")
    assert BETA*(4*460+711)+1<2600
    rate=t/isqrt(B)+Q(460,B)
    assert 3*rate<Q(".003") and rate+Q(711,B)<Q(".001")
    assert Q(".055")+Q(".003")+Q(3,B)<Q(".07")
    assert 3*24**2//2+22*24+44+52<=1500 and 46+34<100


def spectral():
    first()
    r = profile()
    transfer()
    assert Q(96,B)<Q(1,ROOT)
    assert Q(12*ROOT,B)==Q(48,ROOT)
    assert Q(429,10)+Q(72,ROOT)<43
    assert Q(43,ROOT)+Q(260,B)<Q(".012")
    assert Q(43,ROOT)/Q("1.48")<Q(".01")
    assert ROWS[0][0]==2 and ROWS[-1][1]==48
    assert all(p[1]==q[0] for p,q in zip(ROWS,ROWS[1:]))
    assert BREAKS[0]==16 and BREAKS[-1]==64
    fees=(24869,24869,17340,12420,9779,7134,5152,4378,3973,3722,3415,3238)
    for (p,hi,cap),value in zip(ROWS,fees,strict=True):
        fee=Q(value,10**6)
        assert charge(p)<fee
        d=mean_bounds(hi)[0]
        q=max(Q(".0163")-d,Q(".0018"))
        gaps=[]
        for i,j in zip(BREAKS,BREAKS[1:]):
            base,end=B*i//16,B*j//16
            eta=1/(88*PI)+Q(cap,100*ROOT)+Q(72,ROOT**2)+Q(2860,base)+Q("5.44")/isqrt(base)
            assert Q(".055")+eta+Q(20,B)<Q(".18")
            g=Q(".5")+q-d-3*r-fee-eta-Q(100,B)
            w=r+2*eta+Q(1500,B)
            gaps.append(entrance(g,w,35,Q(".0225")/36,base,end,"spectral"))
        print("spectral",p,hi,-(-fee*10**6//1),min(gaps)*10**6//1)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert ROOT**2==4*B and 24**2*3//2+22*24==N and B-1>60*24**2
    assert 505*B < B**4//4 and 16*B**3+1 < 20*B**3
    assert Q("1.022")*3000/2997<Q("1.024")
    assert 14*16+15*Q("1.022")<260
    assert MATCH[0][0]==48 and all(a[1]==b[0] for a,b in zip(MATCH,MATCH[1:]))
    spectral()
    direct()
    rotated()
    for row in MATCH:
        matched(*row)
