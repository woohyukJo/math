"""Integer and rational checks supporting LongHarmonic.

These check the finite identities, not uniformity in height or in the base.
"""
from collections import Counter
from fractions import Fraction as F
from math import ceil
from random import Random

from verify_weighted_boost import digits


def knots(count):
    # 1-rho*H_k <= k Z_k / K_+ <= 1 and the same relative
    # bounds for the running sum. Check the interpolating pieces too.
    rho, K, J = F(1, 1000), 10**11, 10**4
    z, x, H = F(K), F(K), F(1)
    for k in range(1, 801):
        assert (1-rho*H)*K <= k*z <= K
        assert (1-rho*H)*K*H <= x <= K*H
        z1 = k*z/(k+1+rho)
        assert z-z1 == (1+rho)*z1/k
        for r in (F(0), F(1, 11), F(1, 2), F(12, 13), F(1)):
            p = x+r*z1
            f = z-J-(1+rho)*(p-x)/k
            assert z1-J <= f <= z-J
            assert ceil(f) <= z+1
            # Compare the horizontal parameter and harmonic number.
            assert (1-rho*H)*H <= p/K <= H+F(1, k+1)
            harg = H+r/(k+1)
            phi = (1+H-harg)/k
            assert F(1, k+1) <= phi <= F(1, k)
            assert 1+H-k*phi == harg
            count["knots and inverse"] += 1
        x, z, H = x+z1, z1, H+F(1, k+1)


def spatial(rng, count):
    for b in (12, 17, 41, 167, 1019, 10**30+123):
        for _ in range(550):
            h = rng.randrange(3, 13)
            Q, P, D = b**(h-1), b**h, b-1
            i = rng.randrange(1, b-1)
            y = rng.randrange((i+1)*Q, P)
            t = rng.randrange(P)
            a = rng.randrange(-b, b)
            excess = y-i*Q
            assert excess >= Q
            assert digits(y, b)+a == digits(excess, b)+a+i
            assert (y-t+a-1-(excess-t+a+i-1)) % D == 0
            assert (y+digits(y, b)+a-digits(t, b) >= P) == (
                excess+digits(excess, b)+a+i-digits(t, b) >= P-i*Q)
            count["spatial prefixes"] += 1
            u, v, delay = rng.randrange(b-2), rng.randrange(2), rng.randrange(31)
            origin = u*Q+v*(Q//b)+delay
            assert digits(origin+t, b) <= digits(t, b)+u+v+delay
            assert (digits(origin+t, b)-digits(t, b)-origin) % D == 0
            count["fast finish clock"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    sums = Counter()
    knots(sums)
    spatial(Random(141), sums)
    print(dict(sums))
