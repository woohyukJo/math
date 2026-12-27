"""Check the arithmetic used for all-cycle grid bounds and first exits.
No numerical base cutoff or limiting speed is inferred from these tests.
"""
from collections import Counter
from fractions import Fraction as F
from math import log
from random import Random

from verify_linear_drifts import terminal_prefix


def grid_margins(counts):
    # L represents log b. Use inverse powers and logs to avoid building b.
    for L in (10**6, 10**8, 10**10, 10**14):
        for beta in (F(1, L**2), F(1, L), F(1, 12), F(2, 3)):
            omega = F(99, 100)*beta
            unit = beta/L
            for gap in (-75, -1, 0, 1, 75):
                v = gap*unit
                assert omega-omega/8-v-2/L**3 >= 3*omega/4
                d = min(omega, omega-v-2/L**3)
                assert F(99, 100)*omega <= d <= omega
                assert 2*unit < omega/16
                # Time margin in the second row of (4).
                lower = log(float(d)*0.04/100)+0.96*float(d/omega)*(L-150*log(L))
                assert lower > log(2)+12*L/13
                counts["cell margins"] += 1
            assert -3*log(float(beta))-L <= 6*log(L)-L
            assert L/4 > log(16/float(omega))
            counts["loss scale"] += 1


def component_bounds(rng, counts):
    for _ in range(2800):
        W = rng.randrange(40, 10**6)
        b = rng.randrange(2000*W, 10**6*W)
        K = rng.randrange(10, W)
        length = rng.randrange(max(2, K//4), 2*b)
        assert min(b, length+7*K)*W <= 60*b*min(length-1, W)
        counts["union charge"] += 1


def near_linear(b, rng, counts):
    D = b-1
    for _ in range(140):
        order = rng.randint(7, 28)
        k = rng.randrange(b**(order-1)+1, b**order+1)
        top = k-(b+1)*order-6*b
        for d in (0, top, top-1, rng.randrange(top+1)):
            h = 0
            P = 1
            while P*P < k or P < d+D*h+b+3:
                P *= b
                h += 1
            a = d+1
            J = a+D*(k-1)
            assert h <= order+2
            assert a <= P-D*h-b-2
            assert P+D*h+3*D <= J < b**(2*h+2)
            for A, t in ((0, 2), (b, 2), (4*b//5, 3)):
                dh = P-D*h-A-1
                u = 2*h+t
                assert a < dh and dh+D*u <= J < b**u
                w = dh-a
                assert 1 <= w <= D*(k-1-u)
                # At these huge orders we only need quotient and remainder.
                j, r = divmod(w, D)
                assert j+bool(r) <= k-1-u and (j or r)
                counts["drift tests"] += 1
            counts["linear band"] += 1


def every_prefix(b, counts):
    for order in range(1, 10):
        for w in range(1, (b-1)*order+1):
            q = terminal_prefix(b, w, order)
            assert q % b
            counts["terminal digit"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    gen = Random(127)
    grid_margins(stats)
    component_bounds(gen, stats)
    for base in (4, 7, 9, 10, 16, 31, 85, 346, 1000, 10**6+1):
        near_linear(base, gen, stats)
        if base < 400:
            every_prefix(base, stats)
    print(dict(stats))
