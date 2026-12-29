"""Endpoint weights and costs for JoinedWindows."""
from fractions import Fraction as Q
from math import isqrt
from verify_crossing_potential import log_bounds
from verify_reward_shift import loss,psi,W,PI


def joined(B=2**23):
    # H=ceil(2*sqrt(b)), L=floor(b/14).
    rr=isqrt(B)
    n=(isqrt(3*2**22)+1+3)//4
    harmonic=sum(Q(1,i)for i in range(1,n+1))
    u=Q(".667")+W*(2*((harmonic+Q(1,2))/Q("1.41421")+Q(1,2))/PI+Q(22,42))
    assert Q(2,3)+Q(1,3*rr)<Q(".667")
    t=Q(B,14*(B-1))
    assert Q(1,14)*B>500000 and 2*t<1
    extra=4*t*t/(3*14*(1-2*t))
    full=W*14*Q(B,B-14)/rr
    rate=1/(104*PI)+full+psi(t)
    x=(2*u-2*(1-Q(1,500000))*W)/rr+extra
    assert u>2*W
    return loss(B,x,rate)


def grouping(n,L):
    # Integer weights in units 1/L^2. An entry is a list [left,right].
    groups=[]
    for c in range(L-1,n-L+1):
        groups.append([max(0,L-abs(v-c)) for v in range(n)])
    left=[sum(max(0,L-abs(v-c)) for c in range(1-L,L-1)) for v in range(n)]
    assert all(a>=b for a,b in zip(left,left[1:]))
    groups.extend([left,left[::-1]])
    assert sum(left)==(L-1)*L**2
    assert all(sum(col)==L**2 for col in zip(*groups,strict=True))
    for i in range(n-1):
        plus=sum(sum(y[:i+1]) for y in groups if any(y[i+1:]))
        minus=sum(sum(y[i+1:]) for y in groups if any(y[:i+1]))
        assert plus <= (i+1 if i+1<2*L else L)*L**2
        assert minus <= (n-1-i if n-1-i<2*L else L)*L**2


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for L in range(1,16):
        for n in range(2*L-1,5*L+1):
            grouping(n,L)
    val=joined()
    assert val<Q(".0244")
    print("Grouped windows and edge counts passed. Fast loss in millionths", -(-val*10**6//1))
