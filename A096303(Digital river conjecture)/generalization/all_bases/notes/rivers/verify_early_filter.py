"""Integer checks for the early filter, with short proxy intervals.

No small-base threshold or occurrence of a variable drift family is inferred.
"""
from collections import Counter
from math import comb


def s(x, b):
    assert x >= 0
    out = 0
    while x:
        x, r = divmod(x, b)
        out += r
    return out


def prefixes(b, n, counts):
    for r in range(1, 5):
        for k in range(1, n + 1):
            starts = [i for i in range(b**(n - k), b**n) if s(i, b) <= r]
            # Place one digit unit in the leading k slots.
            assert len(starts) <= k * comb(n + r - 1, r - 1)
            for i in starts:
                assert s(i + 1, b) <= r + 1
            counts["restricted prefix counts"] += 1


def placements(b, counts):
    D = b - 1
    h = 4
    P = b**h
    # Shorten the list and the alignment width on this toy scale.
    final = P - D * h - 1
    initial = b * P - D * (h + 1) - 30 * D
    seq = [(initial, 2 * h + 4)]
    for target in (7 * P // 4, 3 * P // 2, 5 * P // 4, final):
        d, n = seq[-1]
        while (d + 1 - final) % D:
            d, n = d + 1 - D, n + 1
            seq.append((d, n))
        target -= (target - final) % D
        tau, rem = divmod(d + 1 - target, D)
        assert not rem and tau >= 1
        seq.append((target, n + tau))
    outer = P // 2
    # Avoid constructing the repunit itself. Track its digit word.
    digits = [1] * (final - outer)
    top = final + D * seq[-1][1]
    for i in reversed(range(len(seq))):
        d, n = seq[i]
        assert top == d + D * n + len(seq) - 1 - i
        assert digits[-1] > 0 and sum(digits) + outer == d
        assert len(digits) + n < 20 * b * P
        counts["joined blocks"] += 1
        if i:
            digits[-1] -= 1
            digits.extend([D] * (n - seq[i - 1][1]))
    for j in range(2 * b + 2):
        R, Z = P // (b * b), b * b + 1
        k, v = divmod(j * P // R, Z)
        assert j * P == (v + k * Z) * R and 0 <= v < Z and k <= j
        counts["aligned centers"] += 1


def chart(b, h, counts):
    D = b - 1
    P = b**h
    a = 3 * D
    d = P - D * h - a
    for i in range(2 * b):
        for y in (P // 7, P // 3, P // 2):
            pos = i * P + y
            v = P - 1 - y
            t = i
            while 0 <= v < P and t < b * P:
                assert v == (t + 1) * P - 1 - pos
                v += s(v, b) + a - s(t, b)
                pos += s(pos, b) + d
                t += 1
            if v >= P:
                assert (t - i) * (D * h + a) >= y + 1
                assert pos == t * P - 1 - (v - P)
                counts["true hits"] += 1
            else:
                counts["other paths"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for b in range(3, 12):
        prefixes(b, 5 if b <= 6 else 4, counts)
        placements(b, counts)
        chart(b, 4, counts)
    print(dict(counts))
    assert counts["true hits"] > 0
