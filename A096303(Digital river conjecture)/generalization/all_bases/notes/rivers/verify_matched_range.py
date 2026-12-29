"""Rational tests for TwoExponents and MatchedRange."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_coherent_spectrum import mean_bounds
from verify_crossing_potential import log_bounds
from verify_digit_profile import first_hits, width_series, activation
from verify_frequency_grid import PI
from verify_harmonic_entrance import width
from verify_aligned_entrance import cosine

B = 2**24
R = 25
RADII = (5,28,171,782)
PAIRS = ((500000,3392),(100000,833),(30000,301),(10000,123))


@cache
def permitted(q,j):
    return width(q,j)


def budget(g,w,base,top):
    lo,hi = 1700,200000
    while lo+1<hi:
        i = (lo+hi)//2
        u = Q(i,100)
        if u*g > log_bounds(1+top/u)[1]:
            hi = i
        else:
            lo = i
    u = Q(hi,100)
    assert u*g > log_bounds(1+top/u)[1]
    q,j = next((q,j) for q,j in PAIRS if q*u<=base)
    assert u >= log_bounds(Q(q))[1]+4
    return u*w, permitted(q,j)-u*w


def two_exponents():
    cosine()
    # First exponent. On the lower half 1/4 >= 2H/(1+2H).
    assert Q(1,2)-log_bounds(Q(4,3))[1] > Q(".2043")
    assert -Q(1,12)+log_bounds(Q(4,3))[0] > Q(".2043")
    assert Q(".2043")-Q(1,16) >= Q(".1418")
    assert Q(14,15)-log_bounds(Q(2))[1] > Q(".2043")
    assert log_bounds(Q(5,4))[0]-Q(1,20) > Q(1,6)
    assert log_bounds(Q(4,3))[0]-Q(1,15) > Q(1,5)
    for k in range(6,26):
        assert log_bounds(Q(k,k-1))[0]-Q(1,2**(k-1)-1) > Q(1,k+1)
    # Second exponent. Small p has a quadratic gain.
    ceiling = Q(".0775")
    assert Q(1,2)-Q(5,4)*log_bounds(Q(4,3))[1]-Q(1,16) > ceiling
    assert Q(1,8)+Q(5,4*2*R)-Q(1,16) > ceiling
    assert Q(5,32)-Q(1,16) > ceiling
    assert 1-Q(5,4)*log_bounds(Q(2))[1]-Q(1,16)+Q(1,2*R) > ceiling
    assert Q(5,8)+Q(1,2)*Q(8,9) > Q(".9")
    assert Q(3,4)*Q(".07")+Q(".9")*Q(".07")**2 < ceiling
    for k in range(5,26):
        r = Q(1,2**(k-1)-1)
        assert r <= Q(5,8*k)
        if k<=6:
            assert Q(3,4*k)-r > ceiling
        else:
            assert r<=Q(1,8*k) and Q(7,8*k*k)>=r
            if k<=11:
                assert Q(3,4*k) > Q(3,4)*Q(".07")+Q(".9")*Q(".07")**2
            else:
                assert Q(5,8)+Q(1,2)*Q(8,9)-k*k*r > Q(".9")
    # Uniform loss in LatticeJump for c=1 and c=4/5.
    assert log_bounds(Q(2*B))[1] < 18
    for p in (1300,):
        a = Q(".6")/p+Q(30,B)
        scaled = a+Q(6,B**2)+Q(6,B)*a
        assert scaled/(1-scaled) < Q(".61")/p+Q(34,B)
    assert Q(5,1)*Q(B,B-1) < Q("5.001")
    assert Q(4,1)*Q(B,B-1) < Q("4.001")
    assert Q(1,25)-Q(1,B-1) > Q(".039")
    assert Q(1,50) > Q(5,1300)


def mean_error(top,h):
    return (Q(1,h)+Q(top-1,4096)*(log_bounds(Q(h))[1]+Q(".81")
                                  +Q(1,30*h**2)))/PI+Q(2*top,B)


def gains():
    levels = first_hits(B,4,depth=19,parts=32,initial_gain=lambda x,b: b*x//(2*b+x))
    gains = []
    for j,level in enumerate(levels):
        need,_,n = activation(B,level,1)
        assert Q(need,B)+Q(2,B-1) < Q(RADII[j],10**6) and n<B//100
        gains.append(need)
    print("one-hit numerators",gains)
    assert Q(1,50) > Q(sum(RADII)+RADII[-1],10**6)+Q(5*151,B)
    assert Q(".96")-Q(".11")-Q(B,B-1)*Q(".02") > Q(".75")
    assert 16*B**3+1 < 4*B**4 and 605*B < B**5//4


@cache
def last_width(seed):
    w,err = width_series(B,Q(seed,1000),5,cell_error=Q(150,131))
    assert err == Q(150,B)
    return w[-1]


def direct_row(p,seed,gap):
    r = Q(RADII[-1],10**6)
    total = Q(sum(RADII),10**6)
    eta = Q("3.35")/p+Q(600,B)
    g = gap-r-total-Q(5*151+128,B)-eta
    w = last_width(seed)
    v = w+r+2*eta+Q(30+3*R**2,B)
    height = Q(1,4*p)+Q(3,p*p)+Q(433,B)
    beta = Q(B,B-1)
    assert Q(1,16)+r+total+Q(5*151,B) < Q(".11")
    assert Q(1,6)+eta+Q(10,B) < Q(".175")
    assert Q(".11")+r+eta+Q(20,B) < Q(".13")
    assert Q("6.17")*beta/(2*p)+Q(10,B)+beta*(height+Q(108,B)) < eta
    assert height<Q(".001") and w+Q(4,B)<Q(".01")
    cost,slack = budget(g,v,B,2*B)
    print("direct",p,seed,-(-cost*10**6//1),slack*10**6//1)
    assert slack>0

MEAN = ((512,600,7),(600,750,6),(750,940,4),(940,1100,4),
        (1100,1200,3),(1200,1250,3),(1250,1275,3),
        (1275,1290,3),(1290,1300,3))
LARGE = ((1300,140,181),(1300,115,140),(1340,100,115),
         (1430,90,100),(1560,82,90),(1740,75,82),(1950,68,75),
         (2160,62,68),(2500,55,62),(2800,50,55),(3200,45,50),
         (3800,40,45),(4400,36,40),(5400,32,36),(6000,30,32))
SMALL = ((1300,1440,115),(1440,1560,90),(1560,1680,82),
         (1680,2060,82),(2060,2320,68),(2320,2500,62),
         (2500,2640,55),(2640,2750,55),(2750,2910,55),
         (2910,3250,50),(3250,3800,45),(3800,5000,40),
         (5000,6100,36),(6100,None,30))
WORDS = {2910:(13,637),3250:(13,620),3800:(14,596),
         5000:(14,554),6100:(15,525)}


def count(high):
    s,v = WORDS[high]
    t = Q(1,s)
    x,y,z = Q(1),Q(0),Q(0)
    for _ in range(R):
        x,y,z = x+y*t+z*t*t,x,y+z
    # v/10000 is a lower bound on the frequency.
    assert (x+y+z)**10000 < Q(B,high)**10000*t**(R*v)
    return Q(v,10000)


def direct():
    assert MEAN[0][0]==512 and MEAN[-1][1]==SMALL[0][0]==1300
    assert SMALL[-1][1] is None and Q(13,72)<Q(181,1000)
    for rows in (MEAN,SMALL):
        assert all(x[1]==y[0] for x,y in zip(rows,rows[1:]))
    for p,hi,h in MEAN:
        direct_row(p,181,Q(7,16)-mean_error(hi,h)-Q(".8")/p-Q(64,B))
    for p,x,y in LARGE:
        direct_row(p,y,Q(x,1000)-Q("4.62")/p-Q(40,B))
    for p,hi,seed in SMALL:
        # The small row and the available large-width rows cover [0,.181].
        reach = seed
        for lo,x,y in reversed(LARGE):
            if lo<=p and x<=reach:
                reach=max(reach,y)
        assert reach>=181,(p,seed)
        if p<1680:
            gap=Q(7,16)-mean_error(hi,3)-Q(".8")/p-Q(64,B)
        else:
            if p<2750:
                margin=min(Q(".0775"),Q(7,44)*(1-Q(hi,4096)))
            else:
                v=Q(1,25) if hi is None else count(hi)
                assert v<=Q(".07")
                margin=Q(".75")*v+Q(".9")*v*v
            gap=margin-Q("4.62")/p-Q(40,B)
        direct_row(p,seed,gap)


MIDDLE = ((48,50,5,59,670),(50,56,5,59,675),(56,80,5,59,680),
          (80,128,5,59,690),(128,256,6,63,750),
          (256,384,7,62,800),(384,512,9,64,840))


def aligned(p,high,k,s,m):
    d=mean_bounds(high)[0]
    seed,edge,w=Q(s,1000),Q(m,1000),Q(".001")
    a=Q(".5")/p+Q(20,B)
    x,y=Q("1.32")/p+Q(1000,B),Q("2.82")/p+Q(1000,B)

    assert 1+Q(1, p)+Q(500, B) < Q("1.022")
    for err, H, scope in ((x, 3, Q("1.27")), (y, 6, Q("4.26"))):
        assert H*Q(1, 2*p)+Q(1, 4*p)+Q(3, p*p)+Q(600, B) < a+err
        assert scope+err+Q("1.5")+d < H
    assert Q(1, 4*p)+Q(3, p*p)+Q(133, B) < Q(1, p)
    u, v = Q(".581")-2*d, Q(".582")+2*d
    lo, hi = u-log_bounds(1+u)[1], min(Q(13,72), v-log_bounds(1+v)[0])
    factor = 1+(1-2*d)/v
    assert 1/(factor**k-1)+1/(factor**(k-1)-1)+2*x < lo
    assert 1/(factor**(k-1)-1) < Q(".1") and Q(".5")-d-2*y > Q(1, k)
    assert Q(1, 6)+x+Q(".1") < Q(".5")-d and hi+2*x < Q(".5")
    assert (hi+2*x)*(1+2*d+2*y)/4 < seed
    pmax = min(Q(1, 6), Q(".031408")+d)+x
    assert Q(".5")+pmax+d+y < edge
    seq, E = width_series(B, seed, 4, cell_error=Q(150, 131), negative_intercept=edge)
    assert seq[-1] < w and E == Q(150, B)
    r=Q({5:695,6:765,7:845,9:980}[k],10**6)
    for level in first_hits(B,3,depth=21,initial_gain=lambda t,b:min(t,b//2)//(k+2)):
        need,_,n=activation(B,level)
        assert Q(need,B)+Q(2,B-1)<r and 2*n<B//10
    assert Q("1.022")*1250/1249<Q("1.023")
    assert pmax<Q(".172") and Q("4.18")+Q(".5")+d+y<Q("5.15")
    assert -Q(1,16)-x-4*r-Q(700,B)>Q("-.11")
    intervals=((B,4*B//3),(4*B//3,2*B)) if p<=50 else ((B,2*B),)
    for base,top in intervals:
        h=Q(".0014") if base==B else Q(".0012")
        rate=(Q("1.023")*Q("5.2")/h+800)/base
        rho,gap=k*rate,rate+Q(1221,base)
        assert rho<Q(".003") and gap<Q(".001") and h*B>10000
        eta=a+h+Q(B,B-1)*(rho+gap)+Q(2,base)
        assert pmax+eta+Q(20,B)<Q(".18")
        G=max(Q(".5163")-2*d,Q(".4375")-d)-x-Q(".0032")-eta-4*r-Q(700,B)
        W=w+r+2*eta+Q(1950,B)
        cost,slack=budget(G,W,base,top)
        print("matched",p,high,base,-(-cost*10**6//1),slack*10**6//1)
        assert slack>0


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    two_exponents()
    gains()
    direct()
    for row in MIDDLE:
        aligned(*row)
