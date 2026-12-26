"""Local checks for SpeedB. All inequalities and counts use integers."""
from collections import Counter


def s(n, b):
    assert n >= 0
    y = 0
    while n:
        n, d = divmod(n, b)
        y += d
    return y


def barrier(b, tally):
    # The smallest proposed c has the largest possible delta.
    c = (b + 1) // 2 + 8
    delta = b - c
    rho = max(0, delta + 8)
    for d in range(1, 9):
        for z in range(rho if d == 8 else 0, b):
            assert -b * d + 2 * z - delta - d >= -8 * b + rho
            tally["barrier inputs"] += 1
    for k in (8, 9, b, b**3, b**4, b**6):
        K = (b - 1) * k
        Y = 1
        while Y < K:
            Y *= b
        weight = (K + Y // b - 1) // (Y // b)
        if weight <= (b + 1) // 2:
            Y = weight * (Y // b)
        assert K <= Y <= 2 * K and s(Y, b) <= (b + 1) // 2
        assert s(3 * K, b) * 2 <= K
        B = (b + 1) * b**k if k <= 10 else 0
        if not B:
            continue
        C = B // b
        for u in (1, 2, b - 1, b + 2):
            for r in (0, K, 3 * K):
                x = B - 1 - r
                nxt = x + s(x, b) + c - s(C - u, b)
                assert B - 1 - nxt == r + s(r, b) - (b - 1) - c - s(u - 1, b)
                tally["high carry steps"] += 1


def terminal(b, tally):
    D = b - 1
    R = 2 * (b - 1).bit_length() + 2

    assert 14 * R + 8 < b
    m = D
    while m % 2 == 0:
        m //= 2
    for phase in range(D // m, D, D // m):
        L = (1 + (phase % D)) * b**3
        for delta in (-b // 4, 0, b // 5):
            x = b * (L - 14 * R - 8) + max(0, delta + 8)
            d = phase
            x += (delta + d - x + L - 14 * R) % D
            for i in range(L - 14 * R, L):
                if x >= b * L:
                    break
                assert x >= b * i - 8 * b
                n, rem = divmod(x - b * i - delta - d, D)
                assert rem == 0 and n >= -12
                k = (delta + d - n) // b
                assert s(x, b) - s(i, b) == delta + d - D * k
                xp = x + s(x, b) + b - delta - s(i, b)
                dp = 2 * d % D
                np, rem = divmod(xp - b * (i + 1) - delta - dp, D)
                assert rem == 0 and np == n + 2 * d // D - k and np >= n
                if 2 * d >= D and 4 * d < 3 * D:
                    assert np > n
                    tally["strict increases"] += 1
                x, d = xp, dp
                tally["count steps"] += 1
            assert x >= b * L
            tally["terminal samples"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for base in range(3, 240):
        barrier(base, counts)
    for base in range(400, 427):
        terminal(base, counts)
    print(dict(counts))
