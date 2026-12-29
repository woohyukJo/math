"""Return areas and the order-five entrance for UniformEntrance."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_coherent_spectrum import ROWS, mean_bounds, B, K, PI
from verify_crossing_potential import log_bounds
from verify_digit_profile import first_hits, activation
from verify_reward_shift import ROWS as REWARDS
from verify_three_digits import areas, PL, PH, DL, DH, D, L, iterate
from verify_matched_range import budget


def first():
    assert B==2**24 and K==88
    assert mean_bounds(48)[0]<Q(".023")<D
    e = Q(48,6*isqrt(B))
    e2 = Q(48**2,12*B)
    x,y = PL+Q(".5"), PH+Q(".5")
    v = lambda s: 1/s**2-1/(1+s)**2
    assert log_bounds(1+1/x)[0]-v(x)*e>1
    assert log_bounds(1+1/y)[1]+v(y)*e+e2/(y*y*(y-D))<1
    assert x-log_bounds(1+x)[1]-e-2*e2>DL
    assert y-log_bounds(1+y)[0]+e/(1-D)**2+D**2/(2*(1-D))<DH
    assert PL+1-DH>Q(".937")
    areas()
    for k,a,b in ((3,Q(".09"),Q(".106")),(6,Q(".01"),Q(".01"))):
        assert (L**k-1)*a>1
        assert (PL+Q("1.5")-D)*b*L**(k-1)>1+b-DL
        assert PH+1-DL+b<Q("1.5")-D
    assert Q(".106") + Q(".01")<DL


def profile():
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
    assert w2/9+Q(23,B)<Q(".00063")
    print("eighth lower iterate in millionths", x*10**6//1)
    levels=first_hits(B,2,depth=21,initial_gain=lambda z,b:min(z,b//2)//5)
    for level,limit in zip(levels,(181,1595),strict=True):
        need,_,n=activation(B,level)
        assert need<=limit and Q(need,B)+Q(2,B-1)<Q(".000096") and 2*n<B//10
    assert Q(".0018")>3*Q(".000096")+Q(46,B)
    assert Q(".031408")+d<Q(".055")
    assert Q(".078")<Q(".5")-d


def transfer():
    assert Q("3.07")+Q(".5")+Q(".023")<Q("3.60")
    assert Q("3.60")*B/(B-1)<Q("3.62")
    assert Q("1.012")*1250/1249<Q("1.013")
    assert Q("3.84")*4096>10000
    assert 14*15+15*Q("1.012")<230
    assert 11+Q("3.60")+Q(1,3)<15
    t=Q("1.013")*Q("3.62")/Q("3.84")
    assert Q("3.84")+Q(B,B-1)*4*t < Q("7.68")
    assert Q(B,B-1)*(4*460+711)+1<2600
    rate=t/4096+Q(460,B)
    assert 3*rate<Q(".003") and rate+Q(711,B)<Q(".001")
    assert Q(".055")+Q(".003")+Q(3,B)<Q(".07")
    assert 16*B**3+1<20*B**3 and 505*B<B**4//4
    assert Q(".373")*(Q("4.6")+Q(1,3))<Q("1.91")
    assert 3*25**2+45<1950 and 46+34<100


def entrance():
    assert ROWS[0][0]==2 and ROWS[-1][1]==48
    assert all(p[1]==q[0] for p,q in zip(ROWS,ROWS[1:]))
    for p,z,cap in ROWS:
        d=mean_bounds(z)[0]
        fee=Q(min(val for lo,val,_ in REWARDS if lo<=p),10**6)
        q2=max(Q(".0163")-d,Q(".0018"))
        r=Q(".000096")
        checks=[]
        for l,h in ((32,33),(33,36),(36,42),(42,52),(52,64)):
            start,end=l*B//32,h*B//32
            eta=1/(88*PI)+(Q(cap,100)+Q("7.68")-Q("1.91"))/isqrt(start)
            eta+=Q("1.91")/4096+Q(2860,start)
            assert eta<Q(".017") and Q(".055")+eta+Q(10,B)<Q(".073")
            g=Q(".5")-d+q2-3*r-fee-eta-Q(100,B)
            w=Q(".00063")+r+2*eta+Q(1950,B)
            checks.append(budget(g,w,start,end))
        charge=max(t[0] for t in checks)
        slack=min(t[1] for t in checks)
        print("P interval, charge and slack in millionths",p,z,
              -(-charge*10**6//1),slack*10**6//1)
        assert charge<Q(".927574") and slack>Q(".005312")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    first()
    profile()
    transfer()
    entrance()
