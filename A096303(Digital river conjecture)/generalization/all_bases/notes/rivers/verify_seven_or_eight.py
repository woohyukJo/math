"""Common parameter inequalities for SevenOrEight."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_eight_rotations import S, certify
from verify_velocity_bounds import positive_counts, drop_counts, S as T
from verify_frequency_weights import check as check_frequencies


def weights():
    assert 430000*certify(S//64)[4] < S
    assert 2700*certify(S//32)[4] < S//32
    w = certify()
    assert 2048*w[5] < w[0] and 8192*w[5] < S
    b = 2**96
    N = 3*128**2
    assert 128*Q(".694") < 89
    for omega, width, a in (
            (Q(1, 256), Q(1, 430000), 17),
            (Q(1, 192), Q(1, 192*900), 17),
            (Q(1, 96), Q(3, 96*2048), 16),
            (Q(".43"), Q(1, 8192), 10)):
        eps = Q(1, 2**a)
        ratio = 89*(width+2*eps+Q(N+2, b))/(omega-Q(1, 4096)-width-eps-Q(2, b))
        assert 0 < ratio < Q(".44")
        print("weight exponent below", Q(-(-ratio*10000//1), 10000))


def check_case(h, a, t, speed):
    b, V = 2**96, 20
    eps, tau = Q(1, 2**a), Q(1, 2**t)
    G = Q(1, 2**39)
    Gs = 32*G/eps
    assert all(Q(s[a+3], T) >= Gs for s in speed[:h-2])
    assert Gs*eps/16 == 2*G
    assert 4/G < b*eps/32
    assert Q(1, 2**48) < G/4
    assert Q(32*2**66, b) <= tau/4
    first = Q(32*2**66, b)+12*eps/128
    assert first < eps/8
    if a == 10:
        E2 = eps/30
        eta = eps/2
        assert (Q(1, 2**32)+Q(1, b))*129/eps+Q(200, b) < E2
        assert eps/4-2*Q(".08")*eps > E2
        assert 2*E2 < 7*eps/64
        assert eps/9 > 2*E2+Q(1, 2**48)
        assert Q(1, 2)-Q(1, 6)-Q(1, 4)-Q(".08")*eps > Q(1, 16)
    else:
        E2 = Q(1, 2**31)
        eta = 7*eps/32
        assert Q(1, 2**32)+Q(201, b) < E2
        assert 4*E2 < eps/(32*4*V) and 5*E2 < eps/32
    assert eps*(Q(1, 10)-Q(1, 128)) > 2*E2+Q(22, b)
    for j in range(3, h+1):
        err = eta+tau/2
        eta = err+7*tau/2
        assert err+2*tau < 5*eps/8
        old = 2**(66 if j < h else 42)
        E = Q(2, old)
        assert (1+max(eps/8, 2*tau))*(Q(1, old)+Q(1, b))+Q(100, b) < E
        if j < h and j <= 6:
            assert 4*E < tau/(2**27*8*V)
            assert 5*E < tau
        elif j < h:
            assert 2**42*E < tau
        assert E <= G/4 and 2*E+Q(22, b) < eps/128
        assert -eps+eps/16+eps*(Q(1, 10)+Q(j-3, 128))+5*eps/8+Q(1, b) < -eps/8
    assert (100*h+5)*b < eps*b**h/128
    assert 8*32*b**3/eps+1 < eps*b**(h-1)/32


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    weights()
    check_frequencies()
    speed = positive_counts()
    assert all(row[24] <= 2**27 for row in drop_counts(speed)[:4])
    for h, a, t in [(7, 17, 23), (8, 16, 22), (8, 10, 22)]:
        check_case(h, a, t, speed)
    print("three scale and period choices passed")
