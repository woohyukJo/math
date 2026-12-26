"""Finite integral checks for FutureEdges.md.

Work in signed positions relative to a cut. A negative input uses the
complement formula. Test its verification separately with physical digits.
"""
from random import Random
from verify_double_fold import weight, step


def align(b, p, J0, star):
    D, l, delta = b - 1, p // 4, (b - 1) * p // 2
    Q = b ** (l + 1)
    i = (b ** l + delta - J0 - 1) % Q + 1
    i += (star - 1 - J0 - i) % D * Q
    assert 1 <= i <= Q * D
    J = J0 + i
    assert (J - delta) % Q == b ** l
    assert (J + 1 - star) % D == 0
    return J


def before(b, x, J):
    assert x < 0
    return x + J - weight(-x - 1, b)


def height(b, x):
    assert x
    k = 0
    while not x % b:
        k += 1
        x //= b
    return k


def physical():
    total = 0
    for b in range(3, 17):
        D = b - 1
        e, k, p = 3, 50, 6
        V = b ** (p + 1) + b - 1
        # In the actual comparison here J is inferred from the prefix.
        J = e + weight(V, b) + D * k
        Y = (V + 1) * b ** k
        for r in (1, 2, D, b ** 2, b ** 3 + D, b ** 40 - 1):
            assert step(b, Y - r, e) - Y == before(b, -r, J)
            total += 1
    return total


def sample(b, p, k, U, a, rng):
    D, l, delta = b - 1, p // 4, (b - 1) * p // 2
    P = b ** p
    star = P + rng.randrange(P // 10)
    J0 = star + b ** (p - 5)
    J = align(b, p, J0, star)
    Z = U * b ** k
    assert height(b, Z) == k
    assert 25 * k >= 12 * p and Z <= 5 * P
    x, y = -Z - a, -Z + D - a
    X, Y = before(b, x, J), before(b, y, J)
    B = J - delta - Z
    assert height(b, B) == l
    sZ = weight(U, b)
    assert X - B == delta - sZ - a - weight(a - 1, b)
    assert Y - B == delta - sZ - D * k + 1 + D - a + weight(D - a, b)
    assert X - Y == D * (k - 2)
    usual = 25 * k >= 13 * p or 4 * D * p <= 100 * sZ <= 46 * D * p
    if usual:
        assert Y < B < X
    else:
        assert k < 0.52 * p
    v, w = sorted((X, Y))
    crossed = 0
    while v < 0:
        if w >= 0:
            assert abs(v) + w <= 10 * D * p
            first = before(b, v, J)
            second = step(b, w, star)
            assert (first - second) % D == 0
            assert abs(first - star) < 2 * b ** (p - 5)
            assert abs(second - star) < 2 * b ** (p - 5)
            return int(usual), 1
        v, w = sorted((before(b, v, J), before(b, w, J)))
        crossed += 1
        assert crossed < 8
    z1, z2 = sorted((step(b, v, 0), step(b, w, 0)))
    gap = z2 - z1
    if usual:
        assert gap <= D * (k - p // 400)
    assert gap % D == 0
    if gap:
        R = (gap + 1 + weight(gap - 1, b)) // D
        modulus = b ** (R + 1)
        prev = J - (p + 2) * D
        tau = ((z1 + prev + 2 - b ** R) * pow(D, -1, modulus) - 1) % modulus + 1
        d = prev + 1 - D * tau
        assert d > 0 and step(b, z1 + d, d) == step(b, z2 + d, d)
    return int(usual), 0


def test():
    rng = Random(79371)
    usual = exceptions = splits = 0
    for b in (3, 4, 5, 6, 8, 11, 12, 15):
        D = b - 1
        p = 400
        for k in (192, 197, 200, 211, 250, 300, 397, 400):
            cap = b ** (p - k)
            for U in (1, max(1, cap - 1), rng.randrange(1, 3 * cap)):
                if not U % b:
                    U += 1
                for a in (1, D):
                    good, split = sample(b, p, k, U, a, rng)
                    usual += good
                    exceptions += 1 - good
                    splits += split
    assert usual and exceptions
    return usual, exceptions, splits


def test_splits():
    """Force one endpoint on each side of a test boundary."""
    found = 0
    for b in range(3, 16):
        D, p = b - 1, 62
        P = b ** p
        for phase in range(D):
            star = P + phase
            J = align(b, p, star + b ** (p - 5), star)
            # Binary search only needs opposite signs at the two ends.
            lo = (-J // D - 1) * D
            hi = (-J // D + 3 * p) * D
            assert before(b, lo, J) < 0 <= before(b, hi, J)
            while hi - lo > D:
                mid = lo + D * ((hi - lo) // (2 * D))
                if before(b, mid, J) < 0:
                    lo = mid
                else:
                    hi = mid
            v, w = before(b, lo, J), before(b, hi, J)
            assert hi == lo + D and v < 0 <= w and w - v <= 2 * D
            u1, u2 = before(b, v, J), step(b, w, star)
            assert not (u1 - u2) % D
            assert max(abs(u1 - star), abs(u2 - star)) < 2 * b ** (p - 5)
            found += 1
    return found


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Physical checks of (5)", physical())
    print("Usual heights, exceptional cases, split outcomes", test())
    print("Forced split outcomes", test_splits())
