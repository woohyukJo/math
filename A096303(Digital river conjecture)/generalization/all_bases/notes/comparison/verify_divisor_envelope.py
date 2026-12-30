"""Two rational Poisson bounds, with no list of bases or phase denominators."""
from fractions import Fraction as Q
from math import isqrt
from verify_crossing_potential import log_bounds

PI = Q("3.14159")
UP = Q("3.14160")
S = 10**12
N = 112
SIGMA = Q("1.8")
ROOT = 11585


def ceil_ratio(a, b):
    return -(-a//b)


def root_up(q):
    return Q(isqrt(q.numerator*S*S//q.denominator)+1, S)


def weights(p):
    result = []
    W = log_sum = Q(0)
    for k in range(1, N):
        x = Q(k, N)
        w = (1+x*(1-x)/4-x**3)/(PI*k)
        W += w
        log_sum += (1-x**3)*log_bounds(Q(k))[0]/(UP*k)
        t = p/(2*SIGMA*k)
        inv = sum(1/(1+t*t*Q(3*j*j+3*j+1, 3*16**2)) for j in range(16))/16
        result.append(1+isqrt((w*w*k*S*S/inv)//1))
    assert W < Q("1.63") and log_sum > 3
    # 1.0625 zeta(3/2) / pi, including the integral after the last term.
    assert Q("1.0625")*(sum(root_up(Q(1,k**3)) for k in range(1,65))+Q(1,4))/PI < Q(".89")
    return result


def largest(row):
    return max(d*sum(row[d-1::d]) for d in range(1,N,2))


def integral(p, carrier):
    # The positive and negative frequencies have equal absolute weights.
    a = weights(p)
    H = Q(carrier,100)
    assert 1/(1-Q(".08")**2/(4*SIGMA**2)) < Q("1.004")
    assert 1/(1-(1+H/SIGMA)**2*Q(".04")**2/4) < Q("1.004")
    x = [0]
    while x[-1] < 4000000:
        x.append(x[-1]+max(8,x[-1]//25))
    total = 0
    for i,u in enumerate(x):
        delta = x[min(i+1,len(x)-1)]-x[max(0,i-1)]
        row = []
        for k,ak in enumerate(a,1):
            v = 180*k
            val = sum(ceil_ratio(ak*v*100000,
                                 314159*((u+c*k)**2+v*v))
                      for c in (-carrier, carrier))
            row.append(val)
        total += delta*largest(row)
    # Common denominator for the tail, so the maximum can precede the integral.
    tail = Q(2*180*largest([k*ak for k,ak in enumerate(a,1)]),
             S*(x[-1]-N*carrier))/PI
    return Q(sum(a), S), Q("1.004")*total/(2*S)+tail, len(x)


def bounds(p, carrier, a, m, price):
    A,M,nodes = integral(p, carrier)
    print("P, carrier, nodes, mass / integral in millionths", p, carrier, nodes,
          -(-A*10**6//1), -(-M*10**6//1))
    assert A<a and M<m
    pp = 1+1/(12*p*p)
    q = pp+1/(2*p)
    beta = Q(1,5)
    w = Q("1.63")
    L = Q(1,222)+(w*p+Q(9,ROOT))/ROOT+w*root_up(2*p*q/(3*beta*ROOT))
    C = pp+q*((Q(".804")+L)/SIGMA)**2
    head = root_up(UP*SIGMA*p*C*a*m)
    argument = Q(11586)/(2*PI*SIGMA*beta)
    lg = Q("1.5")+log_bounds(argument)[1]
    assert Q("1.5")+log_bounds(Q(ROOT)/(2*UP*SIGMA*beta))[0] > 14*Q(".694")
    assert lg*w>9
    end = (lg*w-3+p*Q(".89")/(4*SIGMA))/PI
    raw = Q(1,222)+(head+end+beta*(Q(carrier,100)+Q("1.55")+Q(1,3))
                   +Q(40,ROOT))/ROOT
    print("L, head, endpoint, final price in millionths",
          *[-(-z*10**6//1) for z in (L,head,end,raw)])
    assert raw < price


def check():
    assert ROOT**2 < 2**27 < (ROOT+1)**2
    assert Q("3.25")*root_up(1+Q("12.5")/N)/PI < Q("1.1")
    assert Q("1.1")*(Q(".5")+(Q(25,12)+Q(12,25))/PI)<Q("1.48")
    assert Q("2.96")*root_up(Q(N)) < 5*Q("6.66")
    assert Q("3.25")*Q("1.5")/PI < Q("1.63")
    assert Q(1,2)*(Q("1.5")+9+4/SIGMA)<Q("6.5")
    assert Q("6.5")+Q("1.5")<14*Q(".693")
    bounds(Q("34.6"),357,Q("6.66"),Q("6.95"),Q(".0145"))
    bounds(Q(45),375,Q(7),Q("7.36"),Q(".0165"))
    print("Both divisor envelopes passed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
