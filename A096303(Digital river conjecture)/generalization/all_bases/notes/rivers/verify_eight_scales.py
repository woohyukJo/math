"""Rational margins for EightScales, uniform from radix 2**128."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_directional_drop import certificate
from verify_eight_rotations import S, certify


def exp_upper(x):
    return (1-x/4096)**(-4096)


def check_initial():
    v = certify()
    assert v[5]*2048 < v[0] and v[5]*2**13 < S
    C = certificate()
    assert min(C[:5]) >= Q(1, 2**26)
    assert 256*Q(".694") < 178
    z = exp_upper(Q(".46"))
    assert z+Q(".001") < 1+1/z
    e = Q(".694")*128
    assert (1+e)**2 < 2**13 and 1+e < 2**7


def check(short):
    b = 2**128
    eps = Q(1, 2**(20 if short else 11))
    eta = Q(1, 2**14)
    N = 3*256**2
    if short:
        # Bounds after division by omega in both numerator and denominator.
        numerator = Q(3, 2048)+512*(2*eps+Q(N+2, b))
        denominator = 1-Q(3, 2048)-512*(eta+eps+Q(2, b))
    else:
        numerator = Q(1, 2**13)+2*eps+Q(N+2, b)
        denominator = Q(".43")-eta-Q(1, 2**13)-eps-Q(2, b)
    assert denominator > 0
    assert 178*numerator/denominator < Q(".46")
    assert Q(2, 3)+Q(1, 2**13)+eps+Q(10, b) < Q(".68")
    tau = Q(1, 2**26)
    tau2 = eps/(64 if short else 16)
    e2 = eps/(64 if short else 8)
    shift = e2+3*tau2
    V = 20
    G = eps*eps/2**22
    Gs = eps/2**17
    assert Gs*eps == 32*G and 4/G <= 2**65
    assert 4/G < b*eps/32
    assert Q(1, 2**64) <= G/4
    assert Q(32*2**93, b) <= tau/16
    E2 = eps/(60000 if short else 7000)
    if short:
        assert Q(12, 2**38)+tau/16 < e2
        assert Q(2, 2**38)+Q(200, b) < E2
    else:
        assert 12*eps/128+tau/16 < e2
        assert 129/eps*(Q(1, 2**42)+Q(1, b))+Q(200, b) < E2
    assert 4*E2 < tau2/(4*V) and 5*E2 < tau2
    assert e2+tau2 <= 3*eps/16
    assert 2*E2+Q(22, b) < eps/128
    for j in range(3, 9):
        err = shift+tau/2
        shift = err+7*tau/2
        assert shift <= 7*eps/16 and err+2*tau < eps/2
        old = 2**(93 if j <= 7 else 65)
        E = Q(2, old)
        assert (1+2*tau2)*(Q(1, old)+Q(1, b))+Q(100, b) < E
        if j <= 6:
            assert 4*E < tau*tau/(2**26*16*V)
            assert 5*E < tau
        elif j == 7:
            assert 2**65*E < tau
        assert E <= G/4
    assert Q(8*32, 1)/eps*b**3+1 < eps*b**7/32
    return 178*numerator/denominator


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_initial()
    for short in (True, False):
        value = check(short)
        print("short" if short else "long", "exponent upper bound",
              Q(-(-value*10000 // 1), 10000))
