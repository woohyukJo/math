"""Exact finite examples for RelativeSpacing.md and LowSpacing.md.

Run with python -B verify_spacing.py. The estimates at unbounded scales
are proved in the notes. No empirical frequency is used in either proof.
"""
from fractions import Fraction as F
from itertools import product
from math import floor
from random import Random


def digits(n, b):
    s = 0
    while n:
        n, digit = divmod(n, b)
        s += digit
    return s


def step(x, d, b):
    return x + digits(x, b) + d


def first(x, d, b, target):
    while x < target:
        x = step(x, d, b)
    return x


def distance(z):
    return min(z % 1, (-z) % 1)


def good_intervals(offsets, A, side):
    """Intersect all reciprocal-drift bands on [2,8N] exactly."""
    N = side ** (len(offsets) - 1)
    bands = [(F(2), F(8 * N))]
    for v in offsets:
        rate = F(v - min(offsets), A)
        if not rate:
            continue
        new = []
        for lo, hi in bands:
            for k in range(floor(lo * rate), floor(hi * rate) + 2):
                a = max(lo, (k - F(1, side)) / rate)
                z = min(hi, (k + F(1, side)) / rate)
                if z > a:
                    new.append((a, z))
        bands = new
    return bands


def check_bands():
    rng = Random(199714)
    count = 0
    for b, (q, side) in product(range(2, 16), [(2, 7), (3, 4), (4, 3)]):
        D = b - 1
        N = side ** (q - 1)
        P = b ** 52
        A = P * 2 // 3
        assert (A // (16 * N)) ** 4 >= P ** 3
        for _ in range(4):
            v = tuple(rng.randint(0, 2 * P) for i in range(q))
            bands = good_intervals(v, A, side)
            assert sum(hi - lo for lo, hi in bands) >= 2
            lo, hi = max(bands, key=lambda x: x[1] - x[0])
            U = (lo + hi) / 2
            target = A // U
            d = target - (target - A - 1) % D
            assert A <= 16 * N * d and 2 * d <= A and (d - A - 1) % D == 0
            assert all(distance(F(x - min(v), A) * U) <= F(1, side) for x in v)
            k = [round(F(x - min(v), d)) for x in v]
            assert all(abs(x - min(v) - j * d) * side <= 2 * d for x, j in zip(v, k))
            K = max(k)
            pos = list(v)
            for i in range(q):
                for _ in range(K - k[i]):
                    pos[i] = step(pos[i], d, b)
            for n in range(12):
                assert max(pos) - min(pos) <= F(4 * d, side) + (K + n) * D * 104
                pos = [step(x, d, b) for x in pos]
            count += 1
    return count


def extremal(b, n):
    v = 0
    for k in range(1, n + 1):
        v += b ** ((v + k + 1) // (b - 1))
    return v


def check_placement():
    """A small model with two consecutive boundaries inside the prefix."""
    rng = Random(501389)
    count = 0
    for b in range(2, 14):
        D = b - 1
        n = min(2, D)
        V = b * b + 1
        e = 2
        E = e + digits(V, b)
        M = extremal(b, n)
        assert digits(M, b) == n
        assert all(x + digits(x, b) <= M + n for x in range(M + 1))
        # The exponent run is deliberately short for direct iteration.
        k0, tau, K, H = 5, 1, 9, 15
        k1 = k0 + tau
        U1 = 1
        U0 = U1 * b ** tau - 1
        d1 = E + n + digits(U1, b)
        d0 = E + n + digits(U0, b)
        assert d1 == d0 + 1 - D * tau
        center = V * b ** H + M * b ** K
        Y0 = center + U0 * b ** k0
        Y1 = center + U1 * b ** k1
        assert Y1 == Y0 + b ** k0
        assert Y1 + b ** k1 <= center + b ** K
        assert center + b ** K <= (V + 1) * b ** H
        for Y, d, k in [(Y0, d0, k0), (Y1, d1, k1)]:
            for x in [0, 1, b ** k - 1] + [rng.randrange(b ** k) for _ in range(12)]:
                assert step(Y + x, e, b) == Y + step(x, d, b)
        for x in range(center - 2 * (E + n + D * K), center):
            z = first(x, e, b, center)
            assert 0 <= z - center <= E + n + D * K
        for x in range(Y0 - (d0 + D * k0), Y0):
            z = first(x, e, b, Y0)
            assert 0 <= z - Y0 < d0 + D * k0
        count += 1
    return count


def check_descent():
    """Compute both first-exit images in the short-exponent descent."""
    count = 0
    for b in range(2, 12):
        D = b - 1
        k = 4 if b < 5 else 2
        Q = b ** k
        for d in range(2, min(18, Q - D * (k + 1) + 1)):
            J = d + D * k
            old = {first(x, d, b, Q) - Q for x in range(J)}
            new = set()
            for x in range(d - 1 + D * (k + 1)):
                u = first(x, d - 1, b, Q)
                assert u - Q < J
                v = first(u, d - 1, b, 2 * Q)
                assert v - 2 * Q in old
                new.add(first(v, d - 1, b, b * Q) - b * Q)
            assert len(new) <= len(old)
            count += 1
    return count


def check_phases():
    """Compare actual nearest visits with the correction in (3)."""
    count = 0
    for b in range(2, 25):
        m = b - 1
        while m % 2 == 0:
            m //= 2
        d = b ** 10
        for r in range(m):
            cycle = [r]
            while 2 * cycle[-1] % m != r:
                cycle.append(2 * cycle[-1] % m)
            ell = len(cycle)
            for shift, q in enumerate(cycle):
                x = (r - d) % m
                y = (q - d) % m + m
                ys = [y]
                for _ in range(6 * ell):
                    ys.append(step(ys[-1], d, b))
                for _ in range(3 * ell):
                    x = step(x, d, b)
                g = min(abs(z - x) for z in ys if (z - x) % m == 0)
                expected = min(shift, ell - shift) * d
                assert abs(g - expected) <= 2 * m + 12 * ell * (b - 1) * 14
                count += 1
    return count


def check_two_scales():
    """Test the small- and large-difference estimates using actual steps."""
    rng = Random(87331)
    small_count = large_count = 0
    for b in range(2, 16):
        D = b - 1
        a = 36
        H = b ** (2 * a // 3)
        P = b ** a
        A = 2 * H
        trials = 3
        k = (P - A) // D
        J = A + D * k
        # Work in depths below b**k for the small-difference case.
        # The comparator step is F(depth-1) + 1 - J.
        for _ in range(6):
            depths = [P * b * 5 + rng.randrange(H) for i in range(2)]
            positions = []
            for r in depths:
                path = [r]
                while r > 0:
                    r -= J - digits(r - 1, b)
                    path.append(r)
                positions.append(path)
            x, y = positions
            g = abs(x[-1] - y[-1])
            assert g < 200 * b * trials * H
            for i in range(1, min(len(x), len(y))):
                assert abs(x[-i-1] - y[-i-1]) <= g + i * D * (2*a+1)
            small_count += 1
        # The large-difference case uses direct finite iteration.
        for _ in range(4):
            v = rng.randint(0, 4 * H)
            w = rng.randint(200 * b * trials * H, 2 * P - v) + v
            g = w - v
            left = F(g, A) * (1 + F(1, 8 * trials))
            right = F(g, A) * (1 + F(1, 4 * trials))
            period = b - 1
            residue = rng.randrange(period)
            n = round((left + right) / 2)
            n += (residue - n) % period
            assert left < n < right
            d = g // n
            d -= (d - A - 1) % D
            assert A / (1 + F(1, 4 * trials)) <= d <= A / (1 + F(1, 8 * trials))
            assert abs(g - n * d) <= n * D
            # The nominal displacement identity is exact. Check a short
            # portion of the orbit directly to avoid very long examples.
            z = v
            for i in range(1, min(n, 256) + 1):
                z = step(z, d, b)
                assert 0 <= z - v - i * d <= 2 * a * D * i
            large_count += 1
    return small_count, large_count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so every assertion is active.")
    print("Exact simultaneous approximation trials", check_bands())
    print("Prefix placements", check_placement())
    print("First-exit rank descents", check_descent())
    print("Phase comparisons", check_phases())
    print("Two-scale trials", check_two_scales())
