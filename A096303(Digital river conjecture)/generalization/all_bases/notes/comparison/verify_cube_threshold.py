"""Finite checks of the integer identities in CubeThreshold.md.

The growing-base and unbounded-clock estimates use the proofs. This
script does not decide a limiting passage from any fixed finite sample.
"""
from fractions import Fraction
from random import Random


def digit_sum(x, b):
    s = 0
    while x:
        x, u = divmod(x, b)
        s += u
    return s


def check():
    rng = Random(672174)
    steps = orders = seams = 0
    for b in range(2, 74):
        D, M = b - 1, b * b
        for x in range(b ** 3 - D):
            assert x + digit_sum(x, b) <= x + D + digit_sum(x + D, b)
            orders += 1
        for _ in range(520):
            h = rng.randrange(4 * M)
            q = rng.randrange(b)
            t = rng.randrange(b) if _ % 4 else D
            i = h * M + q * b + t
            cost = rng.randrange(-2 * b, 2 * b + 1)
            x = rng.randrange(b ** 3)
            Di = (x - i - cost) % D
            carry, Dj = divmod(2 * Di, D)
            A = cost + digit_sum(h, b) + q
            n, rem = divmod(x - t - A - Di, D)
            assert rem == 0
            x1 = x + digit_sum(x, b) + 1 - cost - digit_sum(i, b)
            n1 = n + carry - (t + A - n + Di) // b - x // M
            assert t + 1 + A + Dj + D * n1 == x1
            assert abs(Fraction(n, b + 1) - Fraction(x, M)) <= Fraction(20, b)
            assert abs(Fraction(n, b) - Fraction(x, M) -
                       Fraction(x, b ** 3)) <= Fraction(20, b)
            steps += 1
            if t == D and q != D:
                assert x1 == A + 1 + Dj + D * (n1 + 1)
                seams += 1
    return steps, orders, seams


def check_half_time():
    """Compute the two-digit root and half-time bound with fractions."""
    count = 0
    for n in range(3, 102, 2):
        unseen = set(range(1, n))
        while unseen:
            i = min(unseen)
            orbit = []
            while i in unseen:
                unseen.remove(i)
                orbit.append(Fraction(i, n))
                i = 2 * i % n
            p = sum(orbit) / len(orbit)
            assert p * len(orbit) == sum(2 * z >= 1 for z in orbit)
            edges = sorted([Fraction(0), Fraction(1), Fraction(1, 2)] +
                           [1 - v for v in orbit])
            speeds = [1 - p + Fraction(sum(t + u >= 1 for u in orbit), len(orbit))
                      for t in edges[:-1]]
            j0 = sum((r - l) / v for l, r, v in zip(edges, edges[1:], speeds))
            half = sum((r - l) / v for l, r, v in zip(edges, edges[1:], speeds)
                       if r <= Fraction(1, 2))
            assert j0 > 1 and Fraction(1, 2) < half < 1
            rest = j0 - 1
            earlier = Fraction(0)
            for l, r, v in zip(edges, edges[1:], speeds):
                dt = (r - l) / (v * (v + 1))
                if dt >= rest:
                    root = l + rest * v * (v + 1)
                    earlier += rest * (v + 1)
                    break
                rest -= dt
                earlier += (r - l) / v
            else:
                raise AssertionError("missing two-digit root")
            assert 0 < root < Fraction(1, 2)
            assert half - earlier >= Fraction(1, 2)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Count updates, ordered edges and seams", check())
    print("Cycle tests of the half-time inequalities", check_half_time())
