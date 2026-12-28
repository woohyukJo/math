"""Rational margins and complemented digits for PeriodicBarrier."""
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_eight_rotations import certify, S
from verify_velocity_bounds import positive_counts, drop_counts, S as T
from verify_triangular_clock import margins


def weight_bounds():
    for divisor, last, target in ((32, 5, 2700), (16, 5, 960), (8, 6, 5400)):
        w = certify(S//divisor)
        assert target*w[last-1] < w[0]
    assert 96*Q(".694") < 67
    b, N = 2**80, 3*96**2
    for w, d, a in ((Q(1, 192), Q(1, 192*900), 16),
                    (Q(1, 96), Q(1, 96*320), 16),
                    (Q(1, 48), Q(1, 48*1800), 14),
                    (Q(1, 24), Q(3, 24*2048), 14),
                    (Q(".365"), Q(1, 8192), 10)):
        eps = Q(1, 2**a)
        loss = Q(1, 2**19) if a != 10 else Q(".002")
        ratio = 67*(d+2*eps+Q(N+2, b))/(w-loss-d-eps-Q(2, b))
        assert 0 < ratio < Q(".47")
        print("exponent at most", Q(-(-10000*ratio//1), 10000))
    r = (1-Q(".47")/4096)**(-4096)
    assert r+Q(".001") < 1+1/r


def allocation(k, a, t, uniform, rates, drops):
    b, G = 2**80, Q(1, 2**35)
    eps, tau = Q(1, 2**a), Q(1, 2**t)
    speed = 32*G/eps
    assert 0 < speed <= Q(1, 2**14)
    assert all(Q(s[a+3], T) >= speed for s in rates[:k-2])
    assert eps*speed/16 == 2*G
    assert 4/G < b*eps/32 and Q(1, 2**40) < G/4
    n = {j: 2**51 for j in (2, 3, 4)}
    if k == 7:
        n[5] = 2**55
    n[k-1] = n[k] = 2**37
    e2 = eps/4 if uniform else eps/8
    eta = e2+eps/16
    for j in range(3, k+1):
        assert 14*Q(n[j], b) < tau/2
        E = Q(11, 10*n[j-1])
        assert (1+eps/4)*(Q(1, n[j-1])+Q(1, b))+Q(100, b) < E
        if j <= 5:
            assert Q(n[j-1], b) <= tau/128
            assert drops[j-3][24] < 2**18
            assert 4*E < tau/(2**18*8*20)
            assert 5*E < tau and 2*tau < eps/4
            eta += 4*tau
        elif j < k:
            assert Q(n[j-1], b) <= tau/32
            assert n[j]*E < 6*tau and 7*tau < eps/4
            assert 20*Q(n[j-1], b)+Q(9, b) < tau
            eta += 9*tau
        if j == k:
            assert eta+2*tau <= 9*eps/16
            assert E < G/2
    assert eps/16-eps/64 > eps/128
    assert Q(1, 2**40)+eps/128 < eps/64
    assert 2*eps/128+Q(22, b) < (eps/16-eps/64)
    assert 8*32*b**3/eps+1 < (G/16)*b**(k-1)
    assert Q(12*b, b**k) < G/16
    assert (100*k+5)*b < eps*b**k/128
    assert 7*eps/8-eps/32-9*eps/16-2*G > eps/4
    assert 7*eps/8-eps/32-9*eps/16-eps/64 > eps/4
    assert (1-Q(1, 8)-eps/32)*3*G-2*G/16-G > G


def digit(x, b):
    n = 0
    while x:
        x, d = divmod(x, b)
        n += d
    return n


def complements():
    rng = Random(881)
    for b in (4, 11, 28, 173, 2027):
        for _ in range(200):
            k = rng.randrange(3, 12)
            B, M = b**k, b**(k-1)
            w = rng.randrange(B)
            u = rng.randrange(M)
            y, t = B-1-w, M-1-u
            c = rng.randint(-2*b, 2*b)
            wp = w+digit(w, b)+c-digit(u, b)
            assert B-1-wp == y+digit(y, b)+1-(b+c)-digit(t, b)
            assert (y-t-b-c+w-u+c+1) % (b-1) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    weight_bounds()
    margins()
    rates = positive_counts()
    drops = drop_counts(rates)
    for row in [(6, 16, 22, False), (7, 14, 20, False),
                (7, 10, 20, False), (7, 10, 20, True)]:
        allocation(*row, rates, drops)
    complements()
    print("four scale choices and 1000 reversed periods passed")
