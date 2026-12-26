"""Progression extrema, sparse first losses and periodic reindexing."""

from math import gcd


def digits(x, b):
    assert x >= 0
    result = 0
    while x:
        x, d = divmod(x, b)
        result += d
    return result


def F(x, b):
    return x + digits(x, b)


def next_exponent(b, c, previous):
    D = b - 1
    n, r = divmod(previous + c + 1 + 2 * (-c % D), D)
    assert r == 0
    return n


def check_extrema():
    sparse = full = 0
    for b in range(4, 61):
        D, previous = b - 1, 0
        for c in (1, 2):
            n = next_exponent(b, c, previous)
            assert n == (2 if c == 1 else b + 3)
            Q = b**n
            W = Q + previous
            assert W % D == c % D and digits(W, b) == c
            d = Q - 1 - (-c % D)
            assert d % D == c % D
            assert F(d, b) == W + c
            assert F(b * Q - 1 - (-c % D), b) > b * Q + previous + c
            if W <= 500_000:
                peak, last = 0, None
                for x in range(c, W + 2 * D + 1, D):
                    peak = max(peak, F(x, b))
                    if peak <= x + c:
                        last = x
                    full += 1
                assert last == W
            next_n = next_exponent(b, c + 1, W)
            if c == 2:
                assert next_n == 2 + (b * b + b ** (b + 3) - 2) // D
            for delta in (-1, 0, 1, 2):
                ell = next_n + delta
                for r in range(2 * b):
                    z = (-1 - c - r) % D
                    # This is the actual difference at U=b^ell-1-r and x=b^ell+z.
                    # The high power cancels and only the digit cost D*ell remains.
                    gap = D * ell - 2 - c - F(r, b) - F(z, b)
                    if ell <= 100:
                        assert gap == F(b**ell - 1 - r, b) - F(b**ell + z, b) - c
                    assert gap % D == c % D
                    if gap > W:
                        assert ell >= next_n + 1
                    if r == 0:
                        assert gap == W + delta * D
                    sparse += 1
            previous = W
    return full, sparse


def check_periods():
    checks = 0
    for b in range(4, 22):
        for m in range(1, 51):
            cofactor, k = m, 0
            while gcd(cofactor, b) > 1:
                cofactor //= gcd(cofactor, b)
                k += 1
            k = max(2, k)
            assert b**k % (m // cofactor) == 0
            for j in (1, 2, b + 1):
                B = j * b ** (k + 3)
                q = (B * pow(b**k, -1, cofactor)) % cofactor
                while gcd(q, b) != 1:
                    q += cofactor
                shifted = q * b**k
                assert (shifted - B) % m == 0 and shifted % b ** (k + 1)
                for i in (0, 1, b, b**k - 1):
                    for r in (0, 1, b**k - 1):
                        diff = digits(shifted - 1 - r, b) - digits(shifted + i, b)
                        assert diff == (b - 1) * k - 1 - digits(r, b) - digits(i, b)
                        checks += 1
    return checks


def check_reverse():
    checks = 0
    for b in range(4, 18):
        D = b - 1
        for k in (2, 3):
            L = b**k
            for n in (k + 1, k + 3):
                for d in (-b, -1, 0, 2):
                    for t in (0, 1, L - 1, b**n - 1):
                        u = b**n - 1 - t
                        for r in (0, 1, L // 2, L - 1):
                            out = F(r, b) + d - digits(u, b)
                            y = L - 1 - r
                            assert L - 1 - out == F(y, b) + D * (n - k) - d - digits(t, b)
                            assert (out - (u - 1) + d + 1 - 2 * (r - u + d + 1)) % D == 0
                            checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Progression enumeration, sparse comparisons", check_extrema())
    print("Periodic reindexing", check_periods())
    print("Reverse complement and phases", check_reverse())
