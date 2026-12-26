"""Finite identities for RotationStep, UnitFront, SpeedFront and FrontCount."""

from collections import Counter
from fractions import Fraction as Q
from math import ceil
from random import Random


def digits(x, b):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def order(x, b):
    assert x > 0
    val = 0
    while x % b == 0:
        x //= b
        val += 1
    return val


def signed(z, p, b):
    width = b**p
    high, low = divmod(z, width)
    return digits(low, b)+high


def weight_samples(count):
    # The linear phase in W-coordinates has the same fractional comparisons.
    for den in range(2, 22):
        for j in range(den):
            for v in range(-2*den, 3*den):
                if v in (0, den):
                    continue
                # Choose representatives in the open segments between all seams.
                seams = {Q(0), Q(1), Q(2)}
                for k in range(-5, 9):
                    t = Q(den*k-j, v)
                    if 0 < t < 2:
                        seams.add(t)
                times = sorted(seams)
                needed = 1 if v > den else -1
                found = False
                for a, c in zip(times, times[1:]):
                    mid = (a+c)/2
                    prefix_y = (j+v*mid) // den
                    prefix_x = mid // 1
                    # Take one-sided limits in this open affine segment.
                    for x in (a, c):
                        y = (j+v*x)/den
                        if needed*(y-prefix_y-x+prefix_x) > 0:
                            found = True
                assert found, (v, den, j)
                count["seam alternatives"] += 1
    # Exact left limits of f_0 at rational breakpoints.
    for den in range(3, 130, 2):
        seen = {0}
        for x in range(1, den):
            if x in seen:
                continue
            orbit = []
            while x not in seen:
                orbit.append(Q(x, den))
                seen.add(x)
                x = 2*x % den
            orbit.sort()
            mass = Q(1, len(orbit))
            mean = sum(orbit)*mass
            assert mean == sum(x > Q(1, 2) for x in orbit)*mass
            l = max(x for x in orbit if 2*x < 1)
            u = max(1-x+mean-(len(orbit)-1-i)*mass for i, x in enumerate(orbit))
            assert 1-u <= l
            left = mean+sum(x <= 1-u for x in orbit)*mass
            assert (left < 1) == (1-u < l)
            count["initial weights"] += 1


def periods(count):
    for k in range(1000, 18000, 79):
        delta = Q(1, k)
        eta = delta/100
        for j in range(31):
            w = j*delta/10
            c = w/(1-eta)
            assert c <= 4*delta
            assert (w+4*delta)/(1+eta)-c >= 3*delta
            assert (w+4*delta)/(1-eta) <= 8*delta
            assert w+4*delta+8*delta*eta < 8*delta
            for t in (1, 2, 19, 503):
                d = eta/t
                assert (1-c)*d-d/2 > d/4
                assert 3*delta*d/(8*delta) > d/4
                assert Q(1, ceil(12*delta/d)+3) > 2*d
                count["lag inequalities"] += 1


def groups(b, rng, count):
    D = b-1
    for _ in range(120):
        p = rng.randint(2, 11)
        B, T = b**p, b**(p-1)
        j = b**rng.randrange(8)*rng.randint(1, b-1)
        z = rng.randint(-B, B-1)
        shift = D*order(j, b) if z < 0 else 0
        assert digits(j*B+z, b) == digits(j, b)+signed(z, p, b)+shift
        t = rng.randrange(T)
        assert digits(j*T+t, b) == digits(j, b)+digits(t, b)
        assert (j*(B-T)) % D == 0
        count["aligned cuts"] += 1

        q = rng.randrange(1, b**4)
        r = rng.randrange(-(q % b), b)
        u = r*B+rng.randrange(B)
        assert digits(q*B+u, b) <= digits(q, b)+signed(u, p, b)
        t0 = rng.randrange(b**5)
        i = rng.randrange((b-t0 % b)*T)
        assert digits(t0*T+i, b) == digits(t0, b)+signed(i, p-1, b)
        assert (digits(q, b)-digits(t0, b)-q*B+t0*T) % D == 0
        count["upper prefixes"] += 1

        # Pre- and post-cut identities, including one more digit in position.
        k = rng.randint(2, 24)
        Y = rng.randint(1, b-1)*b**k
        C = Y//b
        a = rng.randrange(1, 2*b)
        v = rng.randrange(min(Y, D*k))
        i = C-1-rng.randrange(b**(k-1))
        x = Y-1-v
        out = x+digits(x, b)+a-digits(i, b)
        assert Y-1-out == v+digits(v, b)-D-a-digits(C-1-i, b)
        t = rng.randrange(min(b, 6))
        out = x+digits(x, b)+a-digits(C+t, b)
        assert Y-1-out == v+digits(v, b)+1-D*k-a+digits(t, b)
        count["waiting complements"] += 1


def pivot(count):
    for b in (10**5, 10**6+1, 10**8+3):
        for eps in (Q(1, 1000), Q(1, 100)):
            for xi in (Q(1, 4), Q(1, 3), Q(1, 2)):
                for A in (-b//7, 0, b//9):
                    beta = xi-Q(A, b)
                    j = ceil(b*(xi+eps/4))-A-3
                    assert 1 <= j < b
                    assert beta+eps-Q(j, b) > eps/2
                    assert xi-eps/8-Q(A+3, b)-beta+eps > eps/2
                    count["two margins"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    rng = Random(74)
    weight_samples(stats)
    periods(stats)
    for b in range(4, 129):
        groups(b, rng, stats)
    pivot(stats)
    print(dict(stats))
