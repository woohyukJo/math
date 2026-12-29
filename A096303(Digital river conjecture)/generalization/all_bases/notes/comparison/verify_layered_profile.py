"""Profile, transfer and launch budgets in LayeredProfile."""
from fractions import Fraction as Q
from math import isqrt
from random import Random

from verify_digit_profile import width_series, first_hits, activation

B = 2**30
RADIUS = Q(".00056")
H = Q(".00029")


def initial_gain(x, b):
    return min(x, b//2)//25


def steps(s):
    x, scale = int(s*10**12), 10**12
    assert Q(x, scale) == s
    want = x+scale
    n = 2
    while x < want:
        v = min(x, scale//5)
        x += v*scale//(2*scale+v)
        n += 1
    return n


def profile():
    # Elementary exp enclosures for p_1 and for the two area bounds.
    lo = (1+Q(1, 2**18))**(2**18)
    hi = (1-Q(1, 2**18))**(-2**18)
    assert Q(".081") < 1/(hi-1)-Q(".5") < 1/(lo-1)-Q(".5") < Q(".082")
    assert (1+(Q(".401")-Q(".063"))/4096)**4096 > Q("1.401")
    for d, w, seed, cap in [(".09", ".196", ".058", ".00060"),
                            (".061", ".172", ".049", ".00040")]:
        d, w, seed, cap = map(Q, (d, w, seed, cap))
        t = Q(".582")+2*d
        assert (1-(t-w)/65536)**(-65536) < 1+t
        assert w*(1+2*d)/4 <= seed
        assert Q("1.032")+2*d < Q("1.72")
        widths, E = width_series(B, seed, 4, negative_intercept=Q(".72"))
        assert widths[-1] < cap
        assert Q(".0163")-d-4*(RADIUS+E+Q(1, B)) > Q("-.08")
        print("mean error and widths in millionths", d, [-(-w*10**6//1) for w in widths])
    assert Q(".082")+Q(".09")+Q(".2") < Q(".41")
    assert Q("1.172")+Q(".2") < Q("1.41")
    assert steps(Q(".001")) <= 25 and steps(Q(".008")) <= 20
    assert steps(Q(".030")) <= 16 and Q(".063") > 2*Q(".030")
    assert Q(".59")-Q(".0314")+Q(".09") < Q(".65")
    assert (Q(".063")-Q(".0012")-Q(".008"))/21 > Q(".0012")*Q(65, 35)
    assert Q(".0012")+RADIUS-Q(2, B-1)-Q(".00065") > Q(".001")
    assert (RADIUS-Q(2, B-1))/25 > Q(".0000223")
    assert Q(".00065")/25 > Q(".0000223")
    tests = first_hits(B, 3, initial_gain=initial_gain)
    for j, level in enumerate(tests, 1):
        needed, s, n = activation(B, level)
        assert Q(needed-1, B)+Q(2, B-1) < RADIUS
        assert 2*n < B//10
        print("level, activation numerator, hit time", j, needed, n)


def transfer():
    for b, allowance in [(B, Q(".00062")), (2*B, Q(".00046"))]:
        rate = (Q("1.011")*Q("5.2")/H+2000)/b
        delay = 16*rate
        gap = rate+Q(3021, b)
        assert delay < Q(".00031") and gap < Q(".0000223")
        assert H*b > 10000
        assert Q("1.01")*1250/1249 < Q("1.011")
        assert H+Q(b, b-1)*(gap+delay)+Q(1, b) < allowance
        assert Q("5.15")*b/(b-1) < Q("5.2")
        assert Q(1, b)+Q(".00065")+delay < Q(".001")
        assert Q(".001")*b > 5000
        assert Q(".001") < Q(1, 10)
        print("lower base and allowance", b, allowance)
    assert Q(".09")+Q(".031408") < Q(".122")
    assert Q(".122")+RADIUS+Q(".00060")+Q(4, B) < Q(".13")
    assert Q("4.13")+Q(".00031")+Q(1, B) < Q("4.25")


def launch():
    for b, eta in ((B, Q(".00572")), (2*B, Q(".00500"))):
        err = Q(58, isqrt(b))+Q(80, b)
        s = Q(".001682")
        beta = Q(".0028")
        assert s+err+beta+Q(6000, b) < eta+RADIUS+Q(".0012")
        assert Q(".5")-Q(".057")-(Q(".082")+Q(".057")) >= Q(".30")
        assert 1/(Q(".70")*Q("1.70")) > Q(".8")
        assert Q(".8")*beta/(1+Q(".8")*beta)-err > Q(".0003")
    for p, eta in [(576, ".00552"), (640, ".00497"), (768, ".00415")]:
        beta = Q(".0016")
        err = Q(1, 4*p)+Q(3, p*p)+Q(280, B)
        s = Q("2.2")/(2*p)+Q(10, B)
        assert s+err+beta+Q(6000, B) < Q(eta)+RADIUS+Q(".0012")
        assert beta/(2+beta)-err > Q(".0003")
    assert Q(".41")-Q(".172")-Q(1, 5) > Q(".03")
    assert Q(".03")/5 > Q(".0028")
    assert Q(40, B) < Q(".00001")
    assert 4000*Q(".0003") > 1
    assert Q(".13")+Q(".001")+Q(2, B-1) < Q(".14")
    assert Q(".41")-(Q(".14")+1-Q(".80")) > 0
    assert Q(16, 3*isqrt(B))+Q(225, B) < Q(".001")
    assert Q(".41")-Q(".35")-Q("2.5")/64 > 0
    assert Q(64, 3*isqrt(B))+Q(225, B) < Q(".001")
    assert Q(".14")+1-Q(".80")+Q(20, B) < Q(".35")


def digit_sum(x, b, j):
    u = x
    for _ in range(j):
        x //= b
        u -= (b-1)*x
    return u


def transport_test():
    rng = Random(117)
    cases = 0
    for b in (5, 19, 32, 2**30, 2**34-1):
        D, R = b-1, b**3
        gamma = sum(Q(1, b**j) for j in range(4))
        for _ in range(300):
            i = rng.randrange(b**5)
            x = rng.randrange(-b**6, b**6)
            w = x+rng.randint(-5, 5)*D
            cost = rng.randrange(-2*b, 2*b)
            t, X = Q(i, b**2), Q(x, b**3)
            u = i//b**2*b+rng.randrange((i//b)%b+1)
            n = sum(i//b**j for j in range(2, 6))
            m = sum(w//b**j for j in range(3, 7))
            child = cost+u+D*(m-n)
            assert (i-u*b+child-i-cost) % D == 0
            assert (digit_sum(w, b, 6)-cost-digit_sum(i, b, 5)
                    == digit_sum(w, b, 2)-child-digit_sum(i-u*b, b, 1))
            top = (cost+(t-X)/R)/D
            assert (child+b*t-u-b*X)/D == top+gamma*(t-X)-n+m
            cases += 1
    print("transport identities", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    profile()
    transfer()
    launch()
    transport_test()
