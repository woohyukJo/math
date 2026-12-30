"""Profile, word-count and entrance estimates for AllPeriods22.
Run verify_phase_blocks.py --grid in the comparison directory for the
separate integer scans. This script checks only the deductions from them.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_crossing_potential import log_bounds, partial
from verify_digit_profile import first_hits, activation
from verify_coupled_range import permission
from verify_reduced_denominators import B, BETA, radius, rotated, profile, transfer
from verify_phase_blocks import EDGES, CAPS, FEE, FIXED, FAST

SIGMA = Q(".963")
LIMIT = SIGMA
Q0, J = 100000, 833
H = sum(Q(1,i) for i in range(1,J+1))


def parameters():
    assert Q(3*24**2,2)+22*24+3<=1400
    assert 2**22-1>60*24**2
    assert log_bounds(1+Q(2**24,20))[1] < Q("13.65")
    assert Q("13.65")+1+LIMIT/15<15
    assert Q(20*15,16)==Q("18.75")>log_bounds(Q(Q0))[1]+4
    assert log_bounds(Q(Q0,4))[0]>2
    assert log_bounds(Q(2*J))[0]-H>Q(".01")
    assert 2*J/(1+H)>200
    scaled = (LIMIT+Q(2*J,Q0))/(1+H)
    assert scaled<Q(".118") and Q("1.4")*scaled+Q(6,Q0)<Q(".166")
    assert 1/partial(Q(18))<Q(1,10**6)
    assert Q(1,200)/(1-Q(1,10**6))+2/partial(Q(".70"))<1
    assert 1-Q(".166")+Q(1,3)>1+Q(1,10**6)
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


def entrance(g,w,slope,extra,base,top,kind):
    params = {"long": (Q0,J,SIGMA),"matched": (30000,301,Q(".905")),
              "direct": (10000,123,Q(".888"))}
    q,j,sigma = params[kind]
    if kind!="long":
        assert sigma<permission(q,j)
    assert q*sigma<=base*w and sigma>=20*(w+extra)
    def log(t):
        return log_bounds(1+top*t/sigma)[1]
    assert 1+log(w+extra)<slope*sigma
    gap = sigma*g/w-log(w)
    print(kind,base,top,"slack",gap*10**6//1)
    assert gap>Q(".1004")
    return gap


def long_periods():
    parameters()
    for second,ends in ((False,(Q(0),Q(".520"))),(True,(Q(".520"),Q(1)))):
        for mu in ends:
            assert margin(mu,second)>Q(".0018")
    assert Q(FEE,10**6)+Q(53,B)<Q(".01522")
    assert Q(FIXED,10**6)+Q(21,B)<Q(".004")
    assert FAST==19900
    # Transfer and two hits valid at this base, with d=0.
    r = profile()
    assert radius(4)==Q(".000370")
    transfer()
    assert r==Q(".000322") and Q(".0163")>3*r+Q(52,B)
    assert Q(".082")+1-Q(".118")<1
    assert Q(".081")+1-Q(".128")>Q(".92")
    assert Q(".5")+Q(".032")<Q(".85")
    assert Q(".032")+Q(".003")+Q(3,B)<Q(".07")
    assert Q(".128")/4 < Q(".066")
    edges=(16,17,18,20,24,28,32)
    for i,j in zip(edges,edges[1:]):
        base,top=B*i//16,B*j//16
        eta=Q(".01522")+Q("5.44")/isqrt(base)+Q(2600,base)
        assert Q(".032")+eta+Q(20,B)<Q(".18")
        g=Q(".4963")-3*r-eta-Q(120,base)
        w=r+2*eta+Q(1500,base)
        entrance(g,w,Q(52,3),Q(".066")*3/55,base,top,"long")


def matched(p,high,k):
    d = Q(high,1000)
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
    intervals = ((4,5,1570),(5,6,1400),(6,8,1280)) if p<=56 else ((4,8,1900),)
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
        entrance(G,W,Q(52,3),Q(".066")*3/55,base,top,"matched")


def word_count(n):
    # W = number of occurrences of 01, 001 and 0001 wholly in the word.
    states = {(0,0):1}
    for _ in range(n):
        new = {}
        for (z,w),a in states.items():
            for dest in ((min(3,z+1),w),(0,w+z)):
                new[dest] = new.get(dest,0)+a
        states=new
    assert sum(states.values())==2**n
    return tuple(sum(a for (z,v),a in states.items() if v==i) for i in range(3))


def low_phase(p):
    n=Q(B,p)
    # At most 2349 counts lost below 3, for all distinct length-23 words.
    u=(3-Q(2349)/n)/22
    zeros=(3-Q(302)/n)/23
    assert Q(".12")<=zeros and u<Q(".104")
    assert Q(".12")-Q(8,7)*Q(".12")**2 > Q(".103")
    assert Q(1,16)+2*u/3>u
    return min(Q(".103"),u)


def direct():
    assert word_count(23)==(24,253,1771)
    assert 3*24+2*253+1771==2349 and 3+2*23+23*22//2==302
    levels=first_hits(B,3,depth=17,parts=32,initial_gain=lambda u,b:b*u//(2*b+u))
    radii=(17,96,538)
    for level,a in zip(levels,radii,strict=True):
        need,_,n=activation(B,level,1)
        assert Q(need,B)+Q(2,B-1)<Q(a,10**6) and n<B//100
    r = Q(radii[-1],10**6)
    reductions = Q(sum(radii),10**6)
    assert Q(1,48)>reductions+r+Q(3*25,B)
    assert Q(1,16)+reductions+r+Q(3*25,B)<Q(".11")
    assert Q(".96")-Q(".11")-BETA*Q(".02")>Q(".75")
    extra = Q(13,72*36)
    assert Q(50,B)+extra+Q(20,B)<Q(".01")
    rows = [(p,Q(7,16)-Q(c,1000)-Q(".8")/p-Q(64,B))
            for p,c in zip(EDGES[4:-1], CAPS[4:],strict=True)]
    for p,high in ((1200,1300),(1300,1500),(1500,1800)):
        z=low_phase(high)
        rows.append((p,min(Q(".09"),3*z/4+z*z/2)-Q("2.42")/p-Q(40,B)))
    # For the last two zeros, at most 2*24+253 counts are missing below 2.
    assert (2-301*Q(4000,B))/22 > Q(".070")
    for p,v in ((1800,Q(".070")),(4000,Q(1,23))):
        rows.append((p,3*v/4+Q(".9")*v*v-Q("2.42")/p-Q(40,B)))
    for p,L in rows:
        eta = Q("2.85")/p+Q(600,B)
        height = Q(1,4*p)+Q(3,p*p)+Q(433,B)
        assert height<Q(".001")
        assert Q("5.17")*BETA/(2*p)+Q(10,B)+BETA*(height+Q(108,B))<eta
        assert Q(1,6)+eta+Q(20,B)<Q(".18")
        g=L-r-reductions-eta-Q(120,B)
        w=r+2*eta+Q(1500,B)
        entrance(g,w,35,extra,B,2*B,"direct")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert B==2**22 and 505*B<B**4//4 and 16*B**3+1<20*B**3
    assert EDGES==(56,80,160,240,320,400,600,900,1200)
    rotated()
    long_periods()
    for p,h,k in zip(EDGES[:4],CAPS[:4],(5,5,5,6),strict=True):
        matched(p,h,k)
    direct()
