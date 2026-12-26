"""Finite checks for the individual estimates in MatchedSpacing.md.

The trial count is illustrative. The asymptotic list size and its reduction
are handled by the proof, not by running this script for more bases.
"""
from fractions import Fraction
from math import log
from verify_spacing import digits, step


def check(b):
    D = b - 1
    m = D
    while not m % 2:
        m //= 2
    q, U = 1, b
    while U < 500 * b:
        q += 1
        U *= b
    a, trials = 12 * q, 2
    P = b ** a
    H = P // U
    A = 2 * H
    E = 1000 * D * (U + 1) * (a + 1)
    t = int(a / log(a) ** 2)
    lo = Fraction(A * (4 * trials), 4 * trials + 1)
    hi = Fraction(A * (8 * trials), 8 * trials + 1)

    # Place an initial pair on the same label, one phase apart when possible.
    v = P // 12 + (1 - A - 1 - P // 12) % m
    g = 200 * b * trials * H
    g += (v + A + 1 - g) % m
    w = v + g
    assert v < w < 2 * P
    l, r = g / hi, g / lo
    n = round((l + r) / 2)
    while (pow(2, n, m) * (v + A + 1) - (w + A + 1)) % m:
        n += 1
        assert n < r
    assert (3 * l + r) / 4 <= n <= (l + 3 * r) / 4
    d = (g - E) // n
    d -= (d - A - 1) % D
    assert lo <= d <= hi
    assert abs(g - n * d - E) <= D * n
    x, y = v, w
    for _ in range(n):
        x = step(x, d, b)
    for _ in range(U):
        x, y = step(x, d, b), step(y, d, b)
        assert 0 <= x < y < P * P
        assert not (y - x) % m
        assert E <= 2 * (y - x) <= 3 * E < d
    # At mutual distances below d/2, each neighboring step is longer
    # than twice the distance. This checks the nearest-visit test.

    # A preceding block has stationary coefficient J. Work directly in
    # depths below its end, without constructing the enclosing power.
    J = A + D * ((P - A) // D)
    x = (U + 2) * P + P // 2
    y = x + H - H % m
    ds = []
    while x > 0:
        assert y > 0
        ds.append(y - x)
        x -= J - digits(x - 1, b)
        y -= J - digits(y - 1, b)
    assert y <= 0 and len(ds) > U
    g = y - x
    assert 10 * E < g < 200 * b * trials * H and g % m == 0
    for i, dist in enumerate(reversed(ds[-U:]), 1):
        assert 2 * dist >= g and 4 * dist < P
        assert abs(dist - g) <= 2 * D * a * i and dist % m == 0

    # A short gap with the lower bound on its first image. Sample the
    # progression until both low parts are well inside one common block.
    C, exponent = 1, 0
    while C < a ** 10:
        C *= b
        exponent += 1
    v = 0
    w = 6 * a * D
    assert w <= a ** 3
    d = int((lo + hi) / 2)
    d -= (d - A - 1) % D
    # Force the first candidate into an excluded residue.
    d += D * ((-d * pow(D, -1, C)) % C)
    while any(min(j * d % C, -j * d % C) <= 2 * a ** 4 for j in range(1, t + 1)):
        d += D * (4 * a ** 4 // D + 1)
        assert d <= hi
    assert lo <= d <= hi and (d - A - 1) % D == 0
    x, y = v, w
    first_gap = step(w, d, b) - step(v, d, b)
    assert first_gap >= D * (a - q)
    for i in range(1, U + 1):
        x, y = step(x, d, b), step(y, d, b)
        assert abs(y - x) <= w + 2 * i * D * a < d // 2
        assert not (y - x) % m
        if i <= t:
            assert x // C == y // C
            assert y - x >= first_gap - (i - 1) * D * exponent > 0
    return U, t


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = [check(b) for b in range(2, 12)]
    print("Visits in each of three cases", sum(U for U, t in counts))
    print("Protected small-gap visits", sum(t for U, t in counts))
