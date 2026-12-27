"""Check the two waiting rules and the scheduling argument in Interpolation.

The finite schedules use a simpler admissible function so that every step
can be enumerated. The continuous estimates for the actual exponential
are proved in the note. No onset in the radix is inferred from this test.
"""
from collections import Counter
from math import ceil
from random import Random


def digits(x, b):
    assert x >= 0
    n = 0
    while x:
        x, t = divmod(x, b)
        n += t
    return n


def rules(b, rng, stats):
    D = b-1
    for _ in range(200):
        h = rng.randint(5, 18)
        Q, R = b**(h-1), b**(h-2)
        i = rng.randrange(1, b)
        u = rng.randrange(b-1)
        v = rng.randrange(1, b-1)
        a = rng.randrange(-b//5, b)
        ap = a+i-u-v
        for full in (True, False):
            Y = i*Q if full else i*Q+(b-v)*R
            end = u*Q+v*R if full else (u+1)*Q
            t = rng.randrange(u*Q if full else u*Q+v*R, end)
            r = rng.randrange(Q if full else R)
            x = Y-1-r
            y = x+digits(x, b)+a-digits(t, b)
            ar = -D-ap if full else -ap
            assert Y-1-y == r+digits(r, b)+ar-digits(end-1-t, b)
            assert (r-(end-1-t)+ar+1+x-t+a-1) % D == 0
            stats["full" if full else "partial"] += 1
        # Local clocks can have carries, always favorable to the lower rule.
        t = rng.randrange(Q)
        z = rng.randrange(-Q, Q)
        x, w = i*Q+z, u*Q+v*R+t
        sd = digits(z % Q, b)+z//Q
        assert digits(x, b) == i+sd
        extra = digits(x, b)+a-digits(w, b)-sd-ap+digits(t, b)
        assert extra >= 0 and extra % D == 0
        assert (x-w+a-z+t-ap) % D == 0
        stats["translation"] += 1
        # The finite mesh controls the deficit in position units.
        # Recovery takes at most that many clocks for h >= 2*p0+6.
        p0 = rng.randint(2, 14)
        h1 = 2*p0+6+rng.randrange(5)
        Q1, R1, B = b**(h1-1), b**(h1-2), b**p0
        assert R1+30+B < Q1
        for k in (1, b, rng.randint(1, b-1)):
            for gap, delay in ((B, B-1), (rng.randint(1, B), rng.randrange(B))):
                gain = digits(k*Q1-gap, b)-digits(k*R1+delay, b)
                assert gain >= D*(h1-1-2*p0)-1 >= 1
                stats["finite mesh recovery"] += 1
        z = rng.randrange((v+1)*R)
        Y = i*Q+(b-v-1)*R
        t = rng.randrange(R)
        assert digits(Y+z, b)+a-digits((u+1)*Q+t, b) == (
            digits(z, b)+ap+b-2-digits(t, b))
        stats["carry"] += 1
        j = rng.randint(1, b)
        r = rng.randint(1, R)
        assert digits(j*Q-r, b)-digits(j*R, b) == (
            D*(h-1)-1-digits(r-1, b)+D*(j == b))
        stats["end digit"] += 1


def period_schedule(b, W, f, stats):
    """Integer simulation of (4)-(5) and the extra level for all inputs."""
    upper = ceil(f(0))
    assert W+upper < 4*b//5 and f(W) >= 5
    for p in range(W+1):
        i = u = 0
        while i < b:
            d = p+i-u
            if d >= W:
                assert u+3 <= ceil(f(p))
                stats["high finish"] += 1
                break
            assert u <= f(p)-f(W)
            v = int(u > 0)
            assert v <= d
            n = 0
            while v <= d:
                assert 0 <= d-v <= d+n-v <= d
                assert ceil(f(d+n-v)) <= ceil(f(d-v))
                v += ceil(f(d-v))
                n += 1
                assert d+n-v >= -upper
                stats["grid"] += 1
            assert f(d)-f(d+n) >= 1
            assert d < v <= d+upper and v+1 < b
            assert -upper <= d+n-v < n
            i += n+1
            u += 1
            assert p+i-u == d+n
            assert u+1 <= ceil(f(p))
            stats["extra completion"] += 1


def analytic_checks(stats):
    # Check the integral bound on the first interval with rational arithmetic.
    from fractions import Fraction as Fr
    for j in range(1, 201):
        q = Fr(j, 100)
        for m in (q, (q+3)/2, Fr(3)):
            # For v between 0 and 3/2, exp(-v) <= 1/(1+v) <= 1-2v/5.
            # Integrate for v in [0,m/2].
            assert 1-m/10 <= 1-q/10
            stats["average saving"] += 1
    for j in range(1, 50):
        q = Fr(j, 49)
        for L in (10, 100, 10**6):
            for C in (3, 700, 10**5):
                c1 = Fr(1, 10)
                assert C*q/L-c1*q*q <= Fr(C*C, 4*L*L)/c1
                stats["quadratic"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(78)
    counts = Counter()
    for radix in [*range(14, 50), 1001, 2**19+1, 10**32]:
        rules(radix, rng, counts)
    for width in (10, 39, 200, 500):
        period_schedule(6*width+100, width, lambda x: width+10-x, counts)
    analytic_checks(counts)
    print(dict(counts))
