"""Derivative cutoffs, divisor sums and directional errors for TaperedAverage."""
from fractions import Fraction as Q
from math import isqrt, prod
from verify_moving_frequency import S, PRIMES
from verify_slope_average import root_upper

PI = Q("3.14")
B = 2**42
K = 640
# H, arc count, factor in L_k, allowed error before division by sqrt(b)
CASES = [("2", 1, "1", 335), ("3.1", 5, "1.75", 665), ("3.6", 4, "1.75", 645),
         ("4.5", 4, "1.75", 700), ("5.5", 5, "1.75", 835), ("6", 7, "2", 1000)]


def denominator(r, L=4000):
    ps = PRIMES[:r]
    base = 2**(r-1)
    euler = spread = Q(1)
    for p in ps:
        low = p*isqrt(p*S*S)
        euler *= Q(low, low-S)
        spread *= Q(low+S, low-S)
    terms = [(1, 1)]
    for p in ps:
        for i in range(len(terms)):
            g, v = terms[i]
            g *= p
            while g <= L:
                terms.append((g, 2*v))
                g *= p
    low_part = partial = 0
    for g, v in terms:
        order = g*max(1, base//v)
        a = isqrt(g*S*S)
        low_part += v*S*S//(g*(a+1))
        if order <= L:
            log = (L//order).bit_length()*70
            partial += -(-(200+log)*S*S//(a*100))
        else:
            partial += -(-2*L*S*S//(a*order))
    return Q(partial, S)+Q(2*L, base)*(spread-Q(low_part, S)), euler


def cost(H, M, c, l=52):
    H = Q(H)
    W = Q("2.7")
    R = Q("32.3")
    a = root_upper(H)*R
    p1 = (49+8*M/H)*W
    p2 = 4*M*a/(PI*c)+M/PI*(W*10+1)
    p3 = c*a*Q("1.62")+H/PI*(l+c*Q("2.7")*Q("3.5")+c**2*Q("1.65")*Q("1.62"))
    return p1+p2+p3+4


def scalar():
    assert prod(PRIMES[:13]) > 2**48
    assert prod(Q(p, p-1) for p in PRIMES[:12]) < Q("3.5")
    for r in range(1, 13):
        L, euler = denominator(r)
        assert L < 52 and euler < Q("1.62")
    assert sum(Q(1, i*i) for i in range(1, 11))+Q(1, 10)<Q("1.65")
    assert sum(Q(S, i*isqrt(i*S*S)) for i in range(1, 5))+1 < Q("2.7")
    assert 2*(1+48*Q(".694"))*Q(".71") < 49
    assert Q(2000, 1)/PI < K
    assert (1+Q("6.47")/4096)**4096 > K
    assert (1+Q("9")/4096)**4096 > 12*K
    assert (2+Q("6.47"))/PI < Q("2.7")
    assert 16*K < (PI*Q("32.3"))**2
    assert Q(2*K*2**21, B//80)/PI < 1
    assert Q(100*24*K*36, B) < 1
    for h, m, c, cap in CASES:
        bound = cost(h, m, Q(c))
        assert bound < cap, (h, m, float(bound), cap)
        print("slope, arcs, rounded error, cap", h, m, -(-bound//1), cap)


def directional():
    for p, limit in [(42, Q(".00250")), (44, Q(".00155"))]:
        unit = 2**(p//2)
        s = Q(1, 2000)+Q(10, B)
        for i, (_, _, _, cap) in enumerate(CASES[1:]):
            E = Q(cap, unit)+Q(200, B)
            if i < 2:
                fee = Q("6.21")*E
            else:
                amin = [Q("1.55"), Q("2.4"), Q("3.4")][i-2]
                fee = (Q("3.01")+Q("2.725")/(amin-Q(".55")))*E
            assert fee + s+Q(50, B) < limit
            assert fee+Q(50, B) < Q(".003")
        assert Q(335, unit)+Q(200, B) < Q(".000160")
    # Short complete-cycle test in the slightly wider vertical gap.
    assert (Q("6.25")+Q("19.76")/4) < 12
    assert Q("13.51")*(Q(1, 4*8192)+Q(200, B))+Q(20, B)<Q(".001")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    scalar()
    directional()
