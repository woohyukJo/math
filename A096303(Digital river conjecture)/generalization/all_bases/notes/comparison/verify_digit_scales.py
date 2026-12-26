"""Exact finite checks for DigitScales and AllDepthThreshold.

No floating point arithmetic, scale limit or assumed value of Lambda is used.
"""
from random import Random


def s(x, b):
    assert x >= 0
    total = 0
    while x:
        x, digit = divmod(x, b)
        total += digit
    return total


def S(h, x, b):
    k, u = divmod(x, b ** h)
    return k + s(u, b)


def scales(b, rng):
    D = b - 1
    count = 0
    for h in range(2, 14):
        B = b ** h
        values = [-B - 1, -B, -1, 0, 1, B - 1, B, B + 1]
        values += [rng.randrange(-3 * B, 3 * B) for _ in range(30)]
        for x in values:
            J = rng.randrange(-4 * b, 4 * b)
            y = x - J * (B // b)
            assert (S(h, x, b) - x) % D == 0
            assert S(h, x, b) == S(h - 1, y, b) + J - D * (x // B)
            if -B <= x < 0:
                assert S(h, x, b) == D * h - 1 - s(-1 - x, b)
            if h == 2:
                assert x + S(2, x, b) <= x + D + S(2, x + D, b)
            else:
                i = rng.randrange(3 * B // b)
                Q = rng.randrange(3 * b)
                j = i - Q * (B // (b ** 2))
                w = x + rng.randrange(-2, 3) * D
                u = w - J * (B // b)
                cost = rng.randrange(-2 * b, 2 * b)
                delta = cost - J + Q + D * (w // B - i // (B // b))
                nxt = w + S(h, w, b) + 1 - cost - S(h - 1, i, b)
                small = u + S(h - 1, u, b) + 1 - delta - S(h - 2, j, b)
                assert nxt - J * (B // b) == small
                assert (y - j - delta - (x - i - cost)) % D == 0
                assert (nxt - i - 1 - cost - 2 * (x - i - cost)) % D == 0
            count += 1
    return count


def envelopes(b):
    D = b - 1
    B = b ** 3
    # Reverse and forward scans on each progression. Keep the actual
    # argument attaining the extremum as well as the extremal value.
    total = 0
    for r in range(D):
        best, arg = 10 * B, 0
        for x in reversed(range(-B + r, B, D)):
            v = x + S(3, x, b)
            if v <= best:
                best, arg = v, x
            assert best <= v and 0 <= arg - x <= 3 * D + 1
            total += 1
        best, arg = -1, 0
        for x in range(r, B, D):
            v = x + s(x, b)
            if v >= best:
                best, arg = v, x
            assert best >= v and 0 <= x - arg <= 3 * D
            total += 1
    return total


def crossing(b, rng):
    D = b - 1
    total = 0
    for h in (3, 6, 9):
        B, M = b ** h, b ** (h - 1)
        for k in (h, h + 1, h + 76):
            C = (2 * b + 1) * b ** k
            for _ in range(35):
                delta = rng.randrange(-2 * b, 2 * b + 1)
                u = rng.randrange(b ** k)
                i = C - 1 - u
                w = rng.randrange(b ** k)
                x = C - 1 - w
                new_x = x + s(x, b) + 1 - delta - s(i, b)
                new_w = w + s(w, b) + delta - 1 - s(u, b)
                assert new_w == C - 1 - new_x
                assert (w - u + delta + (x - i - delta)) % D == 0

                # Reflect a decreasing clock at a pivot R M, accounting
                # for its high prefix before translating the residue.
                R = rng.randrange(1, b)
                w = rng.randrange(R * M)
                c = delta - 1
                high, low = divmod(u, M)
                c0 = c - s(high, b)
                new_w = w + s(w, b) + c - s(u, b)
                Y, j = R * M - 1 - w, M - 1 - low
                new_Y = Y + s(Y, b) + 1 - (R + c0) - s(j, b)
                assert new_Y == R * M - 1 - new_w
                assert (Y - j - R - c0 + (w - u + c + 1)) % D == 0

                # Signed state at a new clock origin. A higher borrow
                # supplies exactly D(k-h), before a possible boost.
                X = rng.randrange(-B, B)
                j = rng.randrange(B)
                diff = s(C + X, b) - s(C, b)
                assert diff == S(h, X, b) + (D * (k - h) if X < 0 else 0)
                assert s(C + j, b) - s(C, b) == s(j, b)
                if X < 0:
                    r = -X
                    new_r = r + s(r - 1, b) + delta - D * k + s(j, b)
                    assert new_r == -(X + diff + 1 - delta - s(j, b))
                total += 1
    return total


def main():
    rng = Random(327517)
    bases = range(2, 39)
    print("Signed scale changes", sum(scales(b, rng) for b in bases))
    print("Envelope positions", sum(envelopes(b) for b in bases))
    print("Carry and reflection triples", sum(crossing(b, rng) for b in bases))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
