"""Upper bounds in SlopeAverage, using only integer and rational arithmetic."""
from fractions import Fraction as Q
from math import isqrt, prod
from verify_moving_frequency import S, PRIMES

B = 2**48
K = 800
PI = Q("3.14")


def divisor_estimate(M):
    assert prod(PRIMES)*59 > 2**64
    smooth = [1]
    for p in PRIMES:
        new = []
        for d in smooth:
            u = d
            while u <= M:
                new.append(u)
                u *= p
        smooth = new
    assert len(smooth) == len(set(smooth))
    # Euler sum of g**(-3/2), rounded up; subtract the part g <= M.
    euler = Q(1)
    for p in PRIMES:
        low = isqrt(p*S*S)
        euler *= Q(p*low, p*low-S)
    assert euler < Q("1.62")
    removed, first = 0, 0
    for g in smooth:
        low = isqrt(g*S*S)
        removed += S*S//(g*(low+1))
        j = (M//g).bit_length()
        first += -(-S*S*(200+70*j)//(100*low))
    total = Q(first, S) + 2*M*(euler-Q(removed, S))
    return -(-total.numerator//total.denominator)


def root_upper(x):
    x = Q(x)
    return Q(1+isqrt(x.numerator*S*S//x.denominator), S)


def spectrum(H, M):
    assert 2*H*K == int(2*H*K)
    L = divisor_estimate(int(2*H*K))
    log_bound = 1+Q("2.5")+Q("6.7")
    weight = Q("2.8")
    far = (80+8*M/H+18)*weight
    near = (4*M*root_upper(2*H)/(PI*Q("1.5"))*Q("36.1")
            + M/PI*(log_bound*weight+1))
    stationary = (Q("3.3")/PI*4*root_upper(2*H*K)*Q("1.62")
                  + 2*H/PI*L)
    return far+near+stationary+4


def bounds():
    assert Q(2500, 1)/PI < K
    assert (1+Q("6.7")/4096)**4096 > K
    assert (1+Q("2.5")/4096)**4096 > 12
    assert (Q("6.7")+2)/PI < Q("2.8")
    assert 16*K < (PI*Q("36.1"))**2
    assert 1+56*Q(".694") < 40
    assert (1+Q("1.1")/4096)**4096 > 3
    assert Q(2*K*2**24, B//80)/PI < 1
    assert Q(100*24*K*41, B) < 1
    for H, M, cap in [(Q(2), 1, 1020), (Q("3.6"), 9, 2100), (Q(6), 7, 2600)]:
        a = spectrum(H, M)
        print("H, pieces, rounded estimate, allowance", H, M, -(-a//1), cap)
        assert a < cap
    s = Q(1, 2500)+Q(6, B)
    # The complete-mean estimate at inverse relative period 2**14.
    h = Q(".024")
    assert h/2+Q("2.8")*2**14/(PI**2*h*2**24) < h
    assert Q("1.5") + 1 + Q("1.024") < Q("3.6")
    assert 2+2*h+4*Q(".00046") < Q("2.06")
    V, O = Q("3.6"), Q("2.06")
    E = Q(2100, 2**24)+Q(200, B)
    assert V*E < Q(".00046")
    assert (V+O+Q("1.01"))*E+Q(20, B) < Q(".001")
    assert s+(2*V+O+Q("1.01"))*E+Q(20, B) < Q(".00170")
    E = Q(2600, 2**24)+Q(200, B)
    c = Q("1.5")-Q(".524")
    T = (Q("3.01")+(Q("1.548")+Q("1.125"))/c)*E
    assert T+Q(20, B) < Q(".001")
    assert s+T+Q(30, B) < Q(".00170")
    # One-sided bound at a fixed translate and the graph potential.
    assert Q(1, 2500)+Q(112*2001, 2**24)+Q(6, 2000) < Q(".018")
    assert Q(".018")+Q(2, 2000) < Q(".020")
    assert Q(1574, 574) > (1-Q(1, 4096))**(-4096)
    assert Q(1574, 1024) > (1-Q(".42")/4096)**(-4096)
    assert Q(".476")-Q(".08") == Q(".396")
    assert (1+Q(5, 4096))**4096 > 82
    assert Q(9, 2**14)+Q(1280, B) < Q(".020")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    bounds()
