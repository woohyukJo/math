"""Integer examples for SmallTerminal, SignedChoice and HeightChoices.

These check identities and finite inclusions. No coefficient is assumed
to be an actual critical coefficient in the numerical examples.
"""
from collections import Counter


def s(n, b):
    assert n >= 0
    out = 0
    while n:
        n, digit = divmod(n, b)
        out += digit
    return out


def terminal(b, l, f, c):
    D = b - 1
    W = b**l
    B = W * b**f
    A = D * f - c
    bound = D * (l + f) + abs(c) + 2
    # All states attainable after an entrance from above at an arbitrary
    # clock, dropping outputs outside the small interval. This deliberately
    # permits more starts than a last true entrance would.
    states = set()
    for u in range(B, 0, -1):
        states.update(range(W - 1 - min(bound, W - 1), W))
        new = set()
        for y in states:
            z = W - 1 - y
            yp = y + s(y, b) + c - s(u - 1, b)
            assert W - 1 - yp == z + s(z, b) + A - s(B - u, b)
            if 0 <= yp < W:
                new.add(yp)
        states = new
    return {v for v in states if 2 * v <= W}


def branches(b, k, a, eps, counts):
    D = b - 1
    P, C = b**k, 1 - a
    T = D * P
    lam = 2 * D + 1 - eps
    K = T - lam
    for t0 in ((2 * b - 1) * P, b * P):
        for i in sorted({0, 1, P - 1, P, T // 2, T - 2, T - 1}):
            t = t0 - i
            for y in (-D, -1, 0, 2, T // 2, T - 1, T, T + 1):
                if y < 0:
                    yp = y + K + C - s(-1 - y, b) - s(t - 1 + eps, b)
                    assert T - 1 - yp == lam - C - 1 - y + s(-1 - y, b) + s(t - 1 + eps, b)
                else:
                    yp = y + s(y, b) + C - s(t - 1, b)
                    if y < T:
                        v = T - 1 - y
                        assert T - 1 - yp == v + s(v, b) + a - s(i, b)
                    else:
                        z = y - T
                        assert yp - T == z + s(z, b) + C - D * k + s(i, b)
                assert (yp - (t - 1) + C + 2 - 2 * (y - t + C + 2)) % D == 0
                counts["signed steps"] += 1


def remainders(b, H, counts):
    powers = [b**h for h in range(9 * H // 10, H + 1)]
    x_max = 2 * b**((6 * H + 4) // 5)
    for rem in (0, 1, b**8 + 2, b**(H // 8) + 1):
        for q in (1, b + 4, b**(H // 13) - 1):
            x = q * b**H - 1 - rem
            assert x < x_max
            hits = []
            for u in powers:
                i = x // u
                w = (i + 1) * u - 1 - x
                if x > u * H**10 and w * H**4 > i and w < i + 5 * H:
                    assert w < powers[0] and w // 2 <= i <= H**4 * w
                    hits.append(w)
                counts["heights"] += 1
            assert len(set(hits)) <= 1
            counts["exceptional heights"] += len(hits)


def block_rule(b, counts):
    D = b - 1
    e = 3
    prefixes = [(b**7 - 1) // D]
    exps = [18]
    for tau in (3, 1, 2, 1):
        prefixes.append(prefixes[-1] * b**tau - 1)
        exps.append(exps[-1] - tau)
    prefixes.reverse()
    exps.reverse()
    for i in range(1, len(prefixes)):
        u, v = prefixes[i - 1:i + 1]
        n, m = exps[i - 1:i + 1]
        d, dp = e + s(u, b), e + s(v, b)
        assert dp == d + 1 - D * (m - n)
        assert dp + D * m == d + D * n + 1
        assert (1 + u) * b**n == v * b**m
        for z in (0, 3, b**n // 3, b**n - 1):
            assert e + s(u * b**n + z, b) == d + s(z, b)
        counts["block interfaces"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for b in range(4, 18):
        for a in (-1, 0, 2):
            for eps in (0, 1):
                branches(b, 4, a, eps, counts)
        remainders(b, 320, counts)
        block_rule(b, counts)
    for b in (3, 4, 5, 6):
        for c in (0, -2):
            vals = terminal(b, 2, 2, c)
            counts["inverse lists"] += 1
            counts["terminal offsets"] += len(vals)
    print(dict(counts))
    assert counts["exceptional heights"] > 0 and counts["terminal offsets"] > 0
