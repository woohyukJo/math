"""Finite arithmetic behind LagGain, RelativeSpeedB and UniformHarmonic.

The estimates for the real rotation operator are proved in the notes.
In particular there is no numerical test of convergence to a step here.
"""
from collections import Counter
from fractions import Fraction as F
from math import ceil, exp, floor, log, log2
from random import Random

from verify_rotation_step import digits, signed


def check_gain(gen, counts):
    assert 0.2*exp(0.55)+0.55-1.05 < 0
    for _ in range(1800):
        W = F(gen.randint(1, 550), 1000)
        delta = W/F(gen.randint(2, 500))
        kappa = delta/(200*W)
        c = W*F(gen.randint(2, 9), 10)
        w = min(F(4, 5), c*F(gen.randint(101, 205), 100))
        d = min(F(9, 10), w-c)
        assert c < w <= 3*c and d > 0
        sigma = delta/2
        nu = sigma*c/w
        assert 0 < nu < sigma and nu+c < 1
        for time in [F(0), nu/3, nu]:
            y = -sigma+time*w/c
            assert c+time-y-delta < c
        assert sigma-(1-d)*nu >= delta*d/(18*W) > 2*kappa*d
        steps = (3*W)//(kappa*d)+2
        assert (steps-1)*kappa*d > 3*W
        counts["inserted period"] += 1

    eta = F(1, 200)
    for power in range(8, 20):
        beta = eta/F(10**power)
        for j in range(1, 45):
            d = F(1, 2**j)
            lower = 1/(4800*beta/(eta*d)+2)
            if d <= F(1, 8):
                assert lower >= 2*d
            else:
                assert lower >= F(1, 8)
            counts["deficit growth"] += 1


def low_cycle(b, counts):
    D = b-1
    m = D//(D & -D)
    unseen = set(range(1, m))
    while unseen:
        orbit = []
        p = min(unseen)
        while p in unseen:
            orbit.append(p)
            unseen.remove(p)
            p = 2*p % m
        assert p == orbit[0]
        assert sum(orbit) == m*sum(2*y >= m for y in orbit)
        lows = [i for i, y in enumerate(orbit) if m <= 4*y < 2*m]
        stops = lows[1:]+[lows[0]+len(orbit)]
        assert max(j-i for i, j in zip(lows, stops)) <= 2*ceil(log2(b))+2
        f_left = F(sum(orbit), m)+sum(20*y <= m for y in orbit)
        assert len(orbit)-f_left == sum(20*y > m and 2*y < m for y in orbit)
        counts["initial deficits"] += 1


def weighted_prefix(b, rng, counts):
    D = b-1
    for _ in range(100):
        p = rng.randint(2, 14)
        B, T = b**p, b**(p-1)
        M = max(2, int(b**0.25))
        q = rng.randrange(b**3)*b+rng.randint(M, b-M-1)
        t = rng.randrange(b**3)*b+rng.randint(0, b-M)
        x = rng.randrange(-M*B, M*B)
        i = rng.randrange(M*T)
        assert digits(q*B+x, b) == digits(q, b)+signed(x, p, b)
        assert digits(t*T+i, b) == digits(t, b)+signed(i, p-1, b)
        A = rng.randrange(-b, b)
        A1 = A+digits(q, b)-digits(t, b)
        assert (q*B+x-(t*T+i)+A-x+i-A1) % D == 0
        counts["weight cells"] += 1
        h = 2*p+rng.randint(6, 14)
        k = rng.randint(1, b)
        v = rng.randint(1, B)
        inc = digits(k*b**h-v, b)-digits(k*b**(h-1), b)
        assert inc == D*h-1-digits(v-1, b)+D*int(k == b)
        assert inc-digits(rng.randrange(B), b) >= D*(h-2*p)-1
        counts["finite recovery"] += 1


def relative_parameters(counts):
    # Compare normalized margins in the ideal schedule before rounding.
    for i in range(1, 30):
        eta = F(i, 4000)
        zeta = eta/10
        assert (1-2*zeta)*(1+eta) > 1+eta/2
        assert 1-eta/32-(1-eta/4) > eta/8
        assert (1-eta/2)/(1-eta) > 1
        assert eta/3 > 2*eta/10
        for L in (10**12, 10**16, 10**18):
            n = ceil(log(L)**3)
            assert n+2 < floor(0.2*L**0.5)+1
            for beta in (F(1, L**2), F(1, L), F(1, 2)):
                assert F(1, L**5) < eta*beta/L
                counts["relative scales"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    data = Counter()
    rng = Random(125)
    check_gain(rng, data)
    for radix in range(4, 501):
        low_cycle(radix, data)
    for radix in (9, 17, 26, 100, 307, 4096, 10**12+1):
        weighted_prefix(radix, rng, data)
    relative_parameters(data)
    print(dict(data))
