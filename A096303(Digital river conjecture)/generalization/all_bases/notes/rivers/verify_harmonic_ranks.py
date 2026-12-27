"""Arithmetic tests for HarmonicRanks and the stride k."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_harmonic_holds import H, phi
from verify_repeated_cells import ext
from verify_split_rows import digits as s


def locations(stats):
    for k in range(1, 24):
        for t in range(1, 29):
            lam = F(t, 29)
            X = H[k]+lam/(k+1)
            d = X-lam
            assert X > d > 0 and 0 < X-d < 1
            x, elapsed = X, F(0)
            for j in range(k, 0, -1):
                assert x == H[j]+lam/(j+1)
                elapsed += phi(x)
                x = X-elapsed
            assert elapsed == d and x == lam
            stats["residual location"] += 1


def charts(gen, stats):
    for k in range(1, 36):
        for _ in range(190):
            b = gen.randrange(2*k+9, 6*k+22)
            B = b**gen.randrange(3, 14)
            D = b-1
            C = gen.randint(-b, b)
            L = gen.randrange(1, 2*b)
            z = gen.randrange(-B, (k+2)*B)
            t = gen.randrange(B)
            for pos, clock in ((1, 1), (k+2, 2)):
                # In the first chart the input -B is an included limit.
                a = C+L+pos-clock
                y = pos*B+z
                assert 0 <= y < b*B
                out = y+s(y, b)+C+L-s(clock*B+t, b)
                assert out == pos*B+z+ext(z, B, b)+a-s(t, b)
                assert (out-(clock*B+t+1)+C+L-1
                        - 2*(z-t+a-1)) % D == 0
                stats["parent and child"] += 1
            y = gen.randrange(k*B, (k+1)*B)
            assert (y-B+C+L-1-(y-(k+1)*B+C+L+k-1)) % D == 0
            assert (k+2)*B+y == (2*k+3)*B+(y-(k+1)*B)
            stats["stride and phase"] += 1


def sums(gen, stats):
    for _ in range(1200):
        k = gen.randint(1, 28)
        a = k*gen.randint(1, 16)
        h = gen.randint(35, 240)
        V = gen.randrange(5, 150)
        K = gen.randrange(10, 160)
        base = gen.randrange(k)
        seq = range(base, base+h*k, k)
        lo = {i: gen.randint(-K*V, 0) for i in range(base, seq.stop+a, k)}
        width = {i: lo[i+a]+2*V-lo[i] for i in seq}
        rhs = (sum(lo[i] for i in range(seq.stop, seq.stop+a, k))
               - sum(lo[i] for i in range(base, base+a, k)))
        assert sum(width.values()) == 2*h*V+rhs
        assert rhs <= (a//k)*K*V
        stats["progressions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    totals = Counter()
    rng = Random(170)
    locations(totals)
    charts(rng, totals)
    sums(rng, totals)
    print(dict(totals))
