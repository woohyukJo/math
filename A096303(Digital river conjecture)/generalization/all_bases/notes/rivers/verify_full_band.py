"""Additional checks for the meeting theorem on 128 through 256.

Arguments match verify_radix_band.py. The phase executable must print
the minimum possible coefficients on the individual rotation orbits.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys
from verify_radix_band import run, weight
from verify_fast_delay import U, updiv, interval_power, propose, Bound


def lower_local():
    b, D = 256, 255
    H, V, B = 15*D, 18*D, b*b
    sums = [x//b+x % b for x in range(B)]
    assert b**6+(b**9+1)*12*D < b**11
    assert (b**23+1)*26*D < b**25//2
    assert (4*b**7*26**2+1)*26*D < b**25//2
    for d in (2, 4, 8):
        phases = [d*2**k % D for k in range(8)]

        def word(x, a):
            for i in range(B):
                x = max(x, H)
                x -= (x+a-1-i-phases[i % 8]) % D
                assert 0 <= x < b*B
                x += sums[x//B]+sums[x % B]+a-sums[i]
                if x >= b*B:
                    return x
            return x

        ref = -12
        assert word(V, ref) <= H
        start = V
        for j in range(24):
            if -5-j <= ref and start <= V:
                break
            start = word(start, -5-j)
            assert start < b*B
        else:
            raise AssertionError("Long word did not return")
        assert word(V, -5-D) <= H
        print("local lower", d, j)


def mesh132():
    b, g = 132, 55
    r = F(935, 1000)
    L = (1-r**b)/(1-r)
    assert r >= F(1, 2) and r**(20*b*b)*b**23 <= 1
    for a in range(-7, -2):
        for c in range(-7, a+1):
            m = a-c
            t = F(1, b**3)
            assert 0 <= m <= 4 and m+6 < b
            assert L*r**(g-5-a) < 1-t and L*r**(m+4) > 1+t
            assert (1+t)*r**(-m-4)*(1-r**(m+6)) < (1-t)*(1-r**b)


def raw_weight(b, p):
    r = weight(b, p)
    assert 0 < r < 1 and (1-r**b)*r**p <= 1-r
    return r


def scalar(b, fast, unit, lower, coefficient, time, w):
    z = raw_weight(b, fast-unit)
    assert (1-z**b)*z**(unit-lower) >= 1-z
    return z**(unit-coefficient)*(1-z**time)+z**b < z**w


class Mass(Bound):
    """Directed rounding for the two weights, using the FastDelay inverse."""

    def __init__(self, b, r, p, length):
        assert 0 < r < U
        self.b, self.length, self.M = b, length, b**length
        self.pow = [b**i for i in range(length-1, -1, -1)]
        lo, hi = zip(*(interval_power(r, q) for q in range(b+1)))
        assert (U-hi[b])*interval_power(r, p)[0] >= U*(U-r)
        assert (U-lo[b])*interval_power(r, 95*b*b//100)[1] <= U*(U-r)
        self.prefix = [(U-v)*U//(U-lo[b]) for v in hi]
        self.upper = [updiv((U-v)*U, U-hi[b]) for v in lo]
        self.prefix[-1] = self.upper[-1] = U
        self.w0 = [v*(U-r)//(U-lo[b]) for v in lo]
        self.w1 = [updiv(v*(U-r), U-hi[b]) for v in hi]
        assert min(self.w0) > 0 and self.prefix == sorted(self.prefix)


@lru_cache(maxsize=None)
def split_interval(b, fast, unit, lower, coefficient, time, w):
    p = fast-unit
    assert p >= unit-lower and fast > coefficient and 0 < time < b
    weights = []
    for r in (propose(b, p, 1), propose(b, 95*b*b//100, -1)):
        h = Mass(b, r, p, 8)
        gain = updiv((U-interval_power(r, b)[0]) *
                     interval_power(r, fast-coefficient)[1], U-r)
        weights.append((h, gain))
    M = b**8
    pos = w*M//b
    for i in range(time):
        for j in range(b):
            for lo, hi in ((0, b//2), (b//2, b)):
                top = M
                for h, gain in weights:
                    dm = updiv(h.w1[i]*h.w1[j], U)
                    dm = updiv(dm*(h.upper[hi]-h.prefix[lo]), U)
                    top = min(top, h.inverse(h.mass(pos)+updiv(dm*gain, U)))
                assert pos <= top < M
                pos = top
    return F(pos, M)


def extra(b, y, data, stats):
    l, G, g, low, high, C, N, minimum = data
    d0 = C-low
    assert g-C >= 6 and g-low > 2*d0+4
    assert 1000*(d0+N+1) < 139*b and 2*d0+N+5 <= b
    # The original width-one test at the true minimum c.
    for c in range(low, high+1):
        z = raw_weight(b, g-c)
        assert z**(-(C-c+2))+z**b < 1+z
    if N == 1:
        assert not any(minimum)
        assert G == 1 or (b == 132 and y == 1 and G == 2)
        for a in range(low, high+1):
            assert scalar(b, g, a, low, C+1, 1+C-low, a-low)
            post = a if G == 1 else max(low, a-6)
            assert scalar(b, g, a, low, C+2, 2+C-post, a-low)
        stats["single"] += 1
        return
    # Right entries in blocks 1 and 2. Check the broad width at block 2.
    z = raw_weight(b, g-high)
    assert z**(-d0-2)+z**(b-d0) < 1+z*z
    assert N >= 2 and G == l
    assert (1-z**b)*z**d0 > 1-z
    cycle = [y*pow(2, i, b-1) % (b-1) for i in range(l)]
    L = max(x for x in cycle if 2*x < b-1)
    assert min(a for a in minimum if a) >= L
    for j in range(3, N+2):
        k = j-2
        for i, f in enumerate(cycle):
            if not all(minimum[(i+t) % G] for t in range(k)):
                continue
            fast = L
            assert fast <= minimum[i]
            start, post = low, low
            if (b, y) == (256, 1):
                if cycle[(i+1) % G] in (2, 4, 8):
                    start = -4
                if cycle[(i+2) % G] in (2, 4, 8):
                    post = -4
            # If k=N-1, a failing preceding test would give N in all.
            plus = 0 if j == N+1 else 2
            for a in range(start, high+1):
                args = (b, fast, a, start, C+j, j+C-post, a-start+plus)
                if scalar(*args):
                    stats["one weight"] += 1
                else:
                    v = split_interval(*args)
                    stats["two weights"] += 1
                    print("Split", *args, "upper in millionths", updiv(v.numerator*10**6, v.denominator))
    stats["longer"] += 1


def main(args):
    details = {}
    left = run(*args, details=details)
    assert len(left) == 12
    lower_local()
    mesh132()
    counts = Counter()
    for b, y, *_ in left:
        extra(b, y, details[b, y], counts)
    assert counts == {"single": 2, "one weight": 617, "two weights": 8, "longer": 10}
    print("Additional checks", dict(counts))
    print("Covered all 742 nonzero cycles in the radix band.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    if len(sys.argv) != 4:
        raise SystemExit("Usage: python verify_full_band.py ordered.txt unit.txt phase-executable")
    main([Path(name) for name in sys.argv[1:]])
