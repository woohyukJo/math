"""Area bounds and entry inequalities in RotationAreas and ThreeDigits."""
from fractions import Fraction as Q
from math import prod, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_crossing_potential import log_bounds
from verify_digit_profile import first_hits, activation
from verify_frequency_grid import PRIMES, PI, root_upper
from verify_jump_spectrum import ROWS, K, B
from verify_harmonic_entrance import width

PL, PH = Q(".077"), Q(".087")
DL, DH = Q(".118"), Q(".128")
D = Q(".035")
L = 1+(1-2*D)/(PH+Q(".5")+D)
H = 1+(1+2*D)/(PL+Q(".5")-D)
ERR = Q(150,B)


def integrals():
    # The primitive and mean-square estimates, independent of the cycle.
    x = prod(1+(root_upper(p)-1)/(p*p-root_upper(p)) for p in PRIMES[:6])
    assert x/6 < Q(".211")
    assert prod(1+Q(1,p) for p in PRIMES[:6])/12 < Q(".191")
    e = Q(".211")*48/isqrt(B)
    e2 = Q(".191")*48**2/B
    x, y = PL+Q(".5"), PH+Q(".5")
    v = lambda z: 1/z**2-1/(1+z)**2
    assert log_bounds(1+1/x)[0]-v(x)*e > 1
    assert log_bounds(1+1/y)[1]+v(y)*e+e2/(y*y*(y-D)) < 1
    assert x-log_bounds(1+x)[1]-e-2*e2 > DL
    assert y-log_bounds(1+y)[0]+e/(1-D)**2+D**2/(2*(1-D)) < DH
    assert DL > 1/(L**4-1)+1/(L**3-1)
    assert 1/(L**3-1) < Q(".1")
    assert PL+1-DH > Q(".937")
    assert Q(".031408")+D < PL and PH+DH < Q(".5")-D
    assert Q(".5")+D < Q(".937")
    assert PH+1-DL+DH < Q("1.5")-D


def lower_plus(x):
    if x == 0:
        return Q(0)
    x = min(x,Q(".1"))
    k = next(k for k in range(2,25) if (L**k-1)*x > 1)
    return Q(1,k-1)


def upper_plus(x):
    p = Q(".5")+D-PL+x
    cap = p/(1-p)
    for j in range(2,25):
        if x*H**j+DH >= 1:
            break
        cap = min(cap,Q(1,j-1))
    return cap


def upper_minus(x):
    # exp(x)-1 <= x + x^2/(2(1-x/3)).
    r = (PH+Q("1.5")+D)*(x+x*x/(2*(1-x/3)))
    j = max(j for j in range(25) if H**j*r < 1+x-DH)
    return Q(1,j+2)


def areas():
    n = 1280
    step = DH/n
    minus = [Q(0)]
    for i in range(1,n+1):
        minus.append(minus[-1]+step*upper_minus(i*step))
    low, high = Q(0), Q(0)
    wm, qm = Q(0), Q(1)
    for i in range(n):
        high += step*upper_plus((i+1)*step)
        if low <= minus[n-i]:
            area = min(high,minus[n-i])
            wm = max(wm,area)
            qm = min(qm,PL-(i+1)*step-area)
        low += step*lower_plus(i*step)
    print("d2 ceiling and q2-1 lower bound in millionths", -(-wm*10**6//1), qm*10**6//1)
    assert wm < Q(".0225")
    assert qm > Q(".0018")


def iterate(x, n, r, e=Q(0)):
    for _ in range(n):
        y = log_bounds(1+x/r)[0]-e
        x = Q(y*10**10//1,10**10)
        assert x>0
    return x


def motion():
    assert Q("1.54")>1+PH+1-DL-(Q(".5")-D)
    assert iterate(Q(1),3,Q("1.54")) > DH+Q(".0225")
    s = Q(".0225")/4 + ERR+Q(1,B)
    assert Q("1.62") > 1+Q(".031408")+D+1-(Q(".5")-D)+Q(1,129)
    assert iterate(Q(1),6,Q("1.62"),ERR) > Q(".0225")+s
    assert s/7+ERR+Q(1,B) < Q(".00081")
    levels = first_hits(B, 2, depth=22, initial_gain=lambda z, b: min(z, b//2)//6)
    for level, cap in zip(levels, (221, 2019), strict=True):
        need, _, n = activation(B, level)
        assert need <= cap
        assert Q(need,B)+Q(2,B-1) < Q(".000061") and 2*n < B//10
    assert Q("3.08")+Q(".5")+D < Q("3.64")
    h = Q(".00074")
    assert Q("3.64")*B/(B-1) < Q("3.65")
    assert 18*18+19*Q("1.012") < 400
    assert B*h>10000 and Q("1.012")*1250/1249 < Q("1.013")
    rate = (Q("1.013")*Q("3.65")/h+800)/B
    rho, gap = 4*rate,rate+Q(1221,B)
    assert h+Q(B,B-1)*(rho+gap)+Q(1,B) < Q(".00165")
    assert rho < Q(".003") and gap < Q(".001")
    assert Q(".0018")-3*Q(".000061")-Q(302,B) > 0
    assert Q(".066408")+rho+Q(3,B) < Q(".08")
    assert 3*26**2+45 < 2100
    assert 16*B**3+1 < 20*B**3 and 505*B < B**4//4


def tests():
    fees = (195,163,88,61,49,42,35,35,28,26,26)
    for (p,top,_,d,cap),fee in zip(ROWS,fees,strict=True):
        worst, margin = Q(0), Q(1)
        for i, j in ((32,33),(33,36),(36,48),(48,64)):
            a, z = B*i//32, B*j//32
            eta = 1/(K*PI)+Q(cap,10*isqrt(a))+Q(260,a)+Q(".00165")
            assert eta < Q(".015")
            g = Q(".5018")-Q(d,1000)-Q(fee,10000)-eta-3*Q(".000061")-Q(500,B)
            w = Q(".00081")+Q(".000061")+2*eta+Q(2100,B)
            u = next(Q(n,10) for n in range(260,360)
                     if Q(n,10)*g > log_bounds(1+Q(z*10,n))[1])
            q, k = (10**6, 6275) if u*10**6 <= B else (500000, 3392)
            assert q*u <= B and u >= log_bounds(Q(q))[1]+4
            sigma = width(q, k)
            assert u*w < sigma
            worst = max(worst, u*w)
            margin = min(margin, sigma-u*w)
        print("P interval and charge, slack in millionths", p, top,
              -(-worst*10**6//1), margin*10**6//1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    integrals()
    areas()
    motion()
    tests()
