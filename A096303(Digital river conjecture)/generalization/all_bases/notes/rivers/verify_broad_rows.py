"""Finite identities for BroadRows.md. No estimate is extrapolated."""
from fractions import Fraction as F
from random import Random
from verify_sparse_threshold import digit_sum as s


def check_complements(b, rng):
    D, h = b - 1, 7
    P = b ** h
    u = 2
    N = b ** (h + u)
    I = N // b
    calls = 0
    for J in range(1, b):
        M = (b - J) * b ** (h - 1)
        for _ in range(16):
            delta = rng.randrange(-D, D + 1)
            d = P - D * h - 1 + delta
            for y in (0, M - 1, rng.randrange(M)):
                v = M - 1 - y
                j = rng.randrange(M)
                i = 2 * I + j
                X = i * P + y
                step = X + s(X, b) + d
                yp = step - (i + 1) * P
                vp = M - 1 - yp
                assert s(y, b) + s(v, b) == D * h - J
                assert yp == y + s(y, b) + D * u + delta - 1 - s(N - 1 - i, b)
                assert vp == v + s(v, b) + 1 - (delta - J + 2) - s(j, b)
                assert (v - j - (delta - J + 2) + X + d) % D == 0
                calls += 1
    return calls


def check_cycles():
    count = 0
    for m in range(3, 120, 2):
        unseen = set(range(1, m))
        while unseen:
            i = min(unseen)
            xs = []
            while i in unseen:
                unseen.remove(i)
                xs.append(F(i, m))
                i = 2 * i % m
            l = len(xs)
            p = sum(xs) / l
            H = sum(min(x, 1 - x) for x in xs) / (2 * l)
            assert H <= F(1, 6)
            assert all(min((2 * x) % 1, 1 - (2 * x) % 1) <= 1 - 2 * min(x, 1 - x)
                       for x in xs)
            ends = sorted([F(0), F(1, 2), F(1)] + [1 - x for x in xs])
            V = [1 - p + F(sum(y + x >= 1 for y in xs), l) for x in ends[:-1]]
            cells = list(zip(ends, ends[1:], V))
            left = sum((v - u) * (1 - w) for u, v, w in cells if v <= F(1, 2))
            right = sum((v - u) * (w - 1) for u, v, w in cells if u >= F(1, 2))
            C = sum((v - u) * (1 - 1 / w) for u, v, w in cells if u >= F(1, 2))
            assert left == right == H and C <= H / (1 + 2 * H) <= F(1, 8)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(1079)
    print("Translated comparisons", sum(check_complements(b, rng) for b in range(3, 61)))
    print("Cycle area identities and bounds", check_cycles())
