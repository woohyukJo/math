"""The polynomial and weighted Bessel tests for the first two subgroup indices."""
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt, gcd
from verify_block_spectrum import root, logarithm, rounded
from verify_seam_variation import branch_bounds
from verify_coherent_spectrum import motions
from verify_crossing_potential import log_bounds
from verify_frequency_grid import PI

B=2**23
TOP=3*2**22
ROOT=isqrt(B)
N=120
D=Q(".0011")
UP=Q("3.14160")
SECTORS=(
    # h factor, time radius, time frequency cutoff, speed, rate factor, variation
    (Q("2.5"),Q(".20"),5700,Q("4.6"),Q("1.015"),Q("9.80")),
    (Q("2.25"),Q(".36"),3150,Q("2.4"),Q("1.089"),Q("7.6")),
)
GROUPS=(
    # name, P upper bound, forced primes, excluded primes, ceiling
    ("full",Q("1.501"),1,2,Q('27.57')),
    ("5 and 7",Q("2.917"),35,6,Q('32.74')),
    ("5",Q("2.751"),5,42,Q('32.58')),
    ("7",Q("2.567"),7,30,Q('31.80')),
    ("larger",Q("2.384"),1,210,Q('31.30')),
)


@cache
def polys():
    # For angle pi*x use the nearer endpoint of [0,pi].
    vals=[]
    unit=10**10
    for i in range(1,N):
        x=Q(i,N)
        z=PI*min(x,1-x)
        s=sum((-1)**k*z**(2*k+1)/factorial(2*k+1) for k in range(12))
        c=sum((-1)**k*z**(2*k)/factorial(2*k) for k in range(12))
        assert z**24/factorial(24)<Q(1,unit)
        err=Q(2,unit)+(UP-PI)/2
        s=Q(s*unit//1,unit)
        c=Q(c*unit//1,unit) * (1 if i<=N//2 else -1)
        assert s>err and s+err>0
        # A=pi*x*(1-x)/sin(pi*x)+x*cos(pi*x)
        lo=PI*x*(1-x)/(s+err)+x*(c-err)
        hi=UP*x*(1-x)/(s-err)+x*(c+err)
        assert lo>0 and s>0
        length=root(hi*hi+(x*(s+err))**2)
        vals.append((rounded(hi),rounded(length/(PI*i))))
    upper=[]
    for y,_ in reversed(vals):
        upper.append(max(y,upper[-1] if upper else 0))
    assert Q(385,1000)**2>Q(4,27)
    assert max(upper)<Q("1.04") and sum(upper)<Q(".66")*N
    assert sum(y*y for y in upper)<Q(".57")*N
    return [Q(0)]+[w for _,w in vals]


def measures():
    for (_,limit,_,_,_),bound in zip(GROUPS,(Q(3,2),Q(2*5*7,4*6),Q(2*5*11,4*10),
                                               Q(2*7*11,6*10),Q(2*11*13,10*12)),strict=True):
        assert limit > bound*B/(B-1)
    p=Q("2.917")
    g=p/(2*ROOT)
    delta=2*p/B
    HH=sum(Q(1,i) for i in range(1,N))
    assert (Q("1.04")*(g+delta))*HH/PI<D
    assert 2*N*(Q(".66")*g+Q("1.04")*delta)<Q(".081")
    assert root(2*Q(".57")*N)*g+Q('2.08')*N*delta<Q(".0062")
    assert root(Q(1,2))/PI<Q(".226")
    assert 2*p/(ROOT*PI)<Q(".0007")
    h=2000
    assert delta+1/(PI*h)+g*(log_bounds(Q(h))[1]+Q(".81")+Q(1,30*h*h))/PI<Q(".0016")
    for i in range(-307,307):
        if i>=9 and i<93:
            continue
        a,b=Q(i,100),Q(i+1,100)
        v,e,j=branch_bounds(a,b,D)
        direction=int(i>=-180 and i<9)
        _,_,_,speed,rate,var=SECTORS[direction]
        assert 1+max(abs(a+Q(".5")),abs(b+Q(".5")))+D<speed
        if direction:
            assert 1/(1-Q(".081"))<rate
        else:
            assert rate<Q("1.48") and all(t[6]<=rate for t in motions(a,b,D,Q(".081"),Q(".0062")))
        assert rate*(v+j)+e+j<=var,(i,float(rate*(v+j)+e+j))
    for _,beta,M,H,_,_ in SECTORS:
        assert (isqrt(TOP)+1)/(beta*PI)<M
        assert H*beta**2/ROOT<Q(".001")


def kernel(k,sector):
    alpha,beta,M,H,_,_=SECTORS[sector]
    h=alpha*Q(isqrt(k*2**64),2**32)
    t=h+2*k
    l=2*(1+D)*k+Q(8,3)*h
    end=M+H*k
    assert end>2*h
    r=1/h
    u=1/t
    J=Q(".385")*r+min(Q(".385")*r,u)
    j=logarithm(end/h)+logarithm((end+2*k)/t)+1
    j-=(1+h/t)/2*(1-(h/end)**2)
    variance=Q(2,3)*r+min(Q(2,3)*r,u-h*u*u/3)
    peak=r*r/4+min(r*r/4,u*u)
    return l,J,j,variance,peak


def cost(p,forced,excluded,sector):
    alpha,beta,M,H,rate,var=SECTORS[sector]
    coeff=polys()
    total=Q(0)
    for k in range(1,N):
        lo=gcd(k,forced)
        hi=k
        while gcd(hi,excluded)>1:
            hi//=gcd(hi,excluded)
        if forced==35:
            hi=gcd(hi,35**4)
        l,rec,logs,integral,sup=kernel(k,sector)
        def entry(g):
            head=(rate*p*g+Q(1,4))*root(1+l/(p*g))
            fixed=(logs+p*g*rec)/PI
            moving=k*(integral+p*g*sup)/(2*PI)
            return (head+fixed+var*moving)*root(Q(1,g))
        total+=rounded(coeff[k]*max(entry(lo),entry(hi)))
    error=Q(".226")*p/2+Q(".0007")
    return total+beta*(H+Q(1,3))+rate*(error+Q(12,ROOT))+Q(".001")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    measures()
    for name,p,forced,excluded,cap in GROUPS:
        vals=[cost(p,forced,excluded,i)for i in (0,1)]
        print(name,*[-(-v*10**6//1)for v in vals])
        assert max(vals)<cap
    assert Q("32.74")/ROOT+Q(260,B)<Q(".013")
