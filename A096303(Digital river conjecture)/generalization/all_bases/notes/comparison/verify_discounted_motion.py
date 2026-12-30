"""Rational bounds for DiscountedMotion and PrimitiveReward.

The only numerical inputs here are the coefficient and period bounds.
No digit phase, starting residue or sample of the differential equation is used.
"""
from fractions import Fraction as Q
from math import isqrt
from verify_block_spectrum import root, logarithm

B = 2**22
PI = Q("3.14159")
PI_HI = Q("3.14160")
N = 108
BETA = Q(".18")
SIGMA = Q("1.15")
PRICE = Q(".01516")
ALLOWANCE = Q("1.032")


def reward():
    def L(n):
        return Q("1.5") + logarithm(n / PI)
    W = L(200) / PI
    U = Q(1, 3600) + W * L(1200) / (PI * 2048)
    V = Q(B, B-1)*199*(Q(1, 6000) + L(4000) / (PI * 2048))
    V2 = (Q(B, B-1)*199)**2 / (12 * B)
    Z = (Q(1, 2) + V / (3*(1-V))) * V2
    assert U < Q(".002361") and V < Q(".301")
    assert V2 < Q(".000787") and Z < Q(".000507")
    X = Q(".00524")
    assert 2*U + Z < X
    E = X + (10+logarithm(Q(B))) / B
    assert E < Q(".00525")
    assert Q(1, 200) + Z + X*B/(B-1) + E/(1-E) < Q(".0161")


def weight(k):
    x = Q(k, N)
    return (1+x*(1-x)/4-x**3) / (PI*k)


def application(d, t):
    base = B*(1+t)//2
    pmin, pmax = Q(d*t), Q("1.009")*d*t
    # If the least prime factor is p<N then P/(dt) >= p/(p-1).
    assert Q(N, N-1) > Q("1.009")
    # Round square roots below in denominators and above elsewhere.
    rb = isqrt(base)
    h = BETA/rb
    assert h*pmax < Q(1, 2)
    assert 2*SIGMA*N < rb/(PI_HI*BETA)
    D = pmax/isqrt(d*base)
    p = 1+1/(12*pmin**2)
    q = p+1/(2*pmin)
    W = sum(weight(k) for k in range(1, N))
    mean = (1-Q(1, t))*D + 2*pmax/base
    M = Q(1, 2*N)+mean*W+Q(8, base)
    # D / sqrt(P h) = sqrt(P / (d beta sqrt(b))).
    L = M+W*root(2*pmax*q/(3*d*BETA*rb))
    C = p+q*((Q(".804")+L)/SIGMA)**2
    delta = M
    for k in range(1, N):
        y = PI_HI*k*SIGMA
        # P^2 (x+1/(1+x)) = P (y + P^2/(P+y)), x=y/P.
        head = root(C*pmax*(y+pmax**2/(pmax+y))/(d*base))
        l = logarithm(rb/(2*PI*k*SIGMA*BETA))
        # (1.5+log(c sqrt(b)))/sqrt(b) decreases here.
        end = (pmax/(4*PI*k*SIGMA)+(Q("1.5")+l)/PI)/isqrt(d*base)
        delta += weight(k)*(head+end)
    E = h/3+Q("5.1")*h*h
    eta = delta+Q("5.1")*h+E+Q(25, base)
    cost = 1+2*delta+E+Q(13, base)
    print("cofactor, index, lower radix, price and excess in millionths",
          d, t, base, -(-eta*10**6//1), -(-(cost-1)*10**6//1))
    assert eta <= PRICE and cost <= ALLOWANCE and delta < Q(".02")
    # Lower bound for the full mean of the fractional part.
    loss = Q(1, 1600)+mean*(Q("1.125")+logarithm(Q(800)))/PI
    assert loss+Q(".0161") < Q(".02")


def transfer():
    # Insert the larger displacement constant in the reflected windows.
    assert ALLOWANCE*3072/3069 < Q("1.034")
    assert 14*15+15*Q("1.034") < 230
    H = Q("3.62")
    u = Q("2.72")
    assert 2048*u/H >= 1536
    slope = Q("1.034")*H/(2*u)
    gamma = Q(B, B-1)
    assert Q(3)*(slope/2048+Q(460, B)) < Q(".003")
    assert slope/2048+Q(1171, B) < Q(".001")
    assert gamma*(4*460+711)+1 < 2600
    assert u+gamma*4*slope < Q("5.44")+2048*(Q(".01522")-PRICE)


def check():
    reward()
    for d in (1, 2, 3):
        for t in (1, 2):
            application(d, t)
    transfer()
    print("Discounted comparisons, fast coefficients and transfer passed.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
