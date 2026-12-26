"""Small exact checks of the signed convention in CriticalRows.

These coefficients need not be the upper thresholds. A skip, or a negative
offset still present at the last row, is recorded separately.
"""
from collections import Counter


def digit_sum(x, b):
    assert x >= 0
    out = 0
    while x:
        x, r = divmod(x, b)
        out += r
    return out


def example(b, h, u, a, x0, counts):
    D = b - 1
    P = b**h
    N = b**u * P
    Q = N * P
    d = P - D * h - a
    m = D
    while m % 2 == 0:
        m //= 2
    assert d > P // 2 and 0 <= x0 < 2 * P
    if (x0 + d) % (D // m):
        counts["unstable"] += 1
        return
    k = (d + 1 - P // 3) // D
    d2 = d + 1 - D * k
    A = (b**d2 - 1) // D
    Y = (A * b**k - 1) * Q
    Z = Y + Q
    assert digit_sum(Y, b) == d and digit_sum(Z, b) == d2
    i = 1
    x, y = x0, x0 - P
    steps = repeats = 0
    while i < N:
        assert x == i * P + y and -P <= y < P and x < Q
        if y >= 0:
            new_y = y + digit_sum(y, b) + u * D - a - digit_sum(N - 1 - i, b)
        else:
            w = -1 - y
            assert (w - (i - 1) + a - 1 + x + d) % D == 0
            tentative = w + digit_sum(w, b) + a - digit_sum(i - 1, b)
            new_y = -1 - tentative
        xn = x + digit_sum(x, b) + d
        assert xn == (i + 1) * P + new_y
        if i in (1, N - 1):
            assert Y + x + digit_sum(Y + x, b) == Y + xn
        x = xn
        steps += 1
        if new_y >= P:
            counts["skip"] += 1
            return
        if new_y < -P:
            repeats += 1
            y = new_y + P
            assert -P <= y < 0
        else:
            i += 1
            y = new_y
    assert steps == N - 1 + repeats and x == Q + y
    if y < 0:
        counts["negative at end"] += 1
        return
    assert (y + d2 - pow(2, N - 1, m) * pow(2, repeats, m) * (x0 + d)) % m == 0
    assert Y + x + digit_sum(Y + x, b) == Z + y + digit_sum(y, b) + d2
    category = str(repeats) if repeats <= 2 else "more than 2"
    counts[f"exit with {category} repeats"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for b in range(3, 16):
        h = 2
        while b**h < 90:
            h += 1
        P = b**h
        for a in (-1, 0, 1, 2, b - 1):
            entries = set(range(6)) | set(range(P - 4, P + 6))
            entries.update(j * P // 9 for j in range(1, 9))
            for x0 in sorted(entries):
                for u in (0, 1):
                    example(b, h, u, a, x0, counts)
    print("Cases", sum(counts.values()))
    for k, n in sorted(counts.items()):
        print(k, n)
    assert counts["exit with 0 repeats"] and counts["exit with 1 repeats"]
