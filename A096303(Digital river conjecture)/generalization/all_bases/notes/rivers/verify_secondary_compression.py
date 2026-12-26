"""Check two consecutive signed words with small illustrative parameters."""
from collections import Counter


def s(x, b):
    assert x >= 0
    out = 0
    while x:
        x, digit = divmod(x, b)
        out += digit
    return out


def trial(b, k, h, a, y0, counts):
    D, P, T = b - 1, b**h, b**k
    L = b + 2
    A = a + s(L - 1, b)
    I = P - L * T
    d = P - D * h - a
    y = y0
    for step in range(2 * T):
        eps, t = divmod(step, T)
        c = A - eps
        i = I + step
        assert s(i, b) == D * h - D * k - c + a + s(t, b)
        x = i * P + y
        out = x + s(x, b) + d - (i + 1) * P
        assert -P <= y < P and -P <= out < P
        if y < 0:
            assert out == y + s(i - 1, b) - s(-1 - y, b) - a
            counts["negative to nonnegative"] += int(out >= 0)
        else:
            assert out == y + s(y, b) - D * k - c + s(t, b)
            j, z = divmod(y, T)
            w = T - 1 - z
            assert (j + 1) * T - 1 - out == w + s(w, b) + c - s(j, b) - s(t, b)
            assert out - j * T == z + s(z, b) + s(j, b) - c - s(T - 1 - t, b)
            counts["cell inputs"] += 1
            if out < j * T:
                counts["bottom exits" if j == 0 else "other exits"] += 1
        y = out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for b in range(3, 13):
        for k in (1, 2):
            for a in (0, 2, b - 1):
                for y in range(-3, 4 * b**k, max(1, b**k // 10)):
                    trial(b, k, 11 + b, a, y, counts)
    print(dict(counts))
    assert counts["bottom exits"] and counts["other exits"] and counts["negative to nonnegative"]
