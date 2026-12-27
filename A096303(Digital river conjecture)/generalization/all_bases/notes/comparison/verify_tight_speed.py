"""Finite checks for the near-unit estimate in TightSpeed."""
from collections import Counter
from random import Random

from verify_weighted_boost import digits, signed


def small_rise(b, rng, counts):
    # Scale the drift by den, keeping the period a multiple of three.
    D = b - 1
    den = 3*b
    period = den*D
    for r in (1, 4, 19, b//2):
        N = 10*period//r + 1
        shift = rng.randrange(-period, period)
        y0 = y = 2*period
        steps = []
        for j in range(N):
            # Include falls, zero changes, and long runs of forward steps.
            advance = rng.randint(-r, 2*r)
            if j % 6 == 0:
                advance = 2*r
            steps.append((y, y+den+advance))
            y += den+advance
        rise = y-y0-den*N
        assert rise >= N*r//3
        z0 = y0+shift
        z1 = z0+rise
        thirds = [(t*period+period//3, t*period+2*period//3)
                  for t in range(z0//period+1, z1//period)]
        assert thirds
        hits = 0
        length = 0
        for j, (a, c) in enumerate(steps):
            u, v = a-j*den+shift, c-(j+1)*den+shift
            assert v-u <= 2*r
            if v <= u:
                counts["nonpositive"] += 1
                continue
            overlap = sum(max(0, min(v, hi)-max(u, lo)) for lo, hi in thirds)
            if overlap:
                hits += 1
                length += overlap
                q = a//den
                delta = (signed(q, 3, b)-digits(j, b))*den+shift
                assert (delta-u) % period == (q*den-a) % period
                assert abs(delta) >= b*den//5
        assert hits*2*r >= length >= len(thirds)*(period//3)
        counts["crossings"] += hits


def refinements(b, rng, counts):
    for k in range(1, 6):
        for _ in range(200):
            h = rng.randrange(k+2, k+12)
            P, N = b**h, b**k
            H = P//N
            v = rng.randrange(3*P)
            q = v//H
            j = rng.randrange(N)
            assert digits(q, b) <= (b-1)*k+2
            u = rng.randrange(3*H)
            t = rng.randrange(H//b)
            assert digits(q*H+u, b)-digits(j*(H//b)+t, b) <= (
                digits(q, b)-digits(j, b)+signed(u, h-k, b)-digits(t, b))
            counts["refinements"] += 1
            x = rng.randrange(P)
            q = rng.randrange(b)
            j = rng.randrange(2*b)
            t = rng.randrange(P//(b*b))
            assert digits(x, b)-digits(j*(P//(b*b))+t, b) == (
                q - digits(j, b)+signed(x-q*(P//b), h-1, b)-digits(t, b))
            counts["passage intervals"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(102)
    stats = Counter()
    for base in (5, 7, 14, 33, 47, 101, 10**35+3):
        refinements(base, gen, stats)
        if 33 <= base <= 101:
            small_rise(base, gen, stats)
    print(dict(stats))
