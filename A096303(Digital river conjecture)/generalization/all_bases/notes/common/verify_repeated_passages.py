"""Finite identities and combinatorial tests for RepeatedPassages.

Physical runs use illustrative parameters and stop at their computed first
exits. These do not establish the high-scale triggering hypothesis.
"""
from collections import Counter
from itertools import product


def s(n, b):
    assert n >= 0
    v = 0
    while n:
        n, d = divmod(n, b)
        v += d
    return v


def odd(n):
    while n % 2 == 0:
        n //= 2
    return n


def schedule(b, weights, tally):
    top = max(weights)
    g = len(weights)
    turns = [r for r in range(g) if weights[r] < top]
    # Choose distinct successive groups by putting the required weight
    # in disjoint higher places. Only their order matters in this check.
    groups = []
    place = 0
    for _ in range(g):
        group = []
        for r in turns:
            v = top - weights[r]
            n = ((b**v - 1) // (b - 1)) * b**place
            assert s(n, b) == v
            group.append((r, n))
            place += v
        groups.append(group)
    for start in turns:
        current = {start}
        for group in groups:
            nxt = set()
            for r in current:
                assert any(rr == r and top - s(n, b) == weights[r]
                           for rr, n in group)
                # No repeat in a whole group is excluded by the test for r.
                # Allow any positive number until the first maximal set.
                for k in range(1, g + 1):
                    rr = (r + k) % g
                    if weights[rr] == top:
                        break
                    nxt.add(rr)
            current = nxt
        assert not current
    tally["threshold arrays"] += 1


def cross(b, h, a, j, x, tally):
    D, m, P = b - 1, odd(b - 1), b**h
    B, N = b**j * P**2, D * b**j * P
    d = P - D * h - a
    start = x
    i = repeats = steps = 0
    w = P - 1 - x
    while x < N * P:
        assert B + x < b * B
        assert s(B + x, b) + d - 1 == s(x, b) + d
        assert x == (i + 1) * P - 1 - w
        assert (w - i + a - 1 + x + d) % D == 0
        if w < -P:
            # Outside the hypotheses on the signed charts. Continue
            # the physical trajectory and check its exit directly.
            tally["left chart"] += 1
            while x < N * P:
                x += s(x, b) + d
                steps += 1
            break
        if w >= 0:
            new = w + s(w, b) + a - s(i, b)
        else:
            new = w + D * h + a - s(i + 1, b) - s(-1 - w, b)
        xn = x + s(x, b) + d
        assert xn == (i + 2) * P - 1 - new
        if new >= P:
            w = new - P
            repeats += 1
            tally["repetitions"] += 1
        else:
            w = new
            i += 1
        steps += 1
        x = xn
        assert steps == i + repeats
        assert x == (i + 1) * P - 1 - w
        tally["signed steps"] += 1
    offset = x - N * P
    assert 0 <= offset < d - 1 + D * (2 * h + j + 1) + 1
    assert (offset + d - pow(2, steps, m) * (start + d)) % m == 0
    if i == N - 1 and steps == i + repeats:
        assert steps == N - 1 + repeats
        p = -pow(2, -i, m) * (x + d) % m
        assert (offset + d + pow(2, N - 1, m) * p) % m == 0
        tally["exits in assigned row"] += 1
    tally["actual exits"] += 1
    return offset, steps


def placement(b, h, j, a, tally):
    P, D, e = b**h, b - 1, 2
    d = P - D * h - a
    tau = max(1, d // (2 * D))
    d2 = d - tau * D
    assert d2 > e
    U = (b**(d2 - e) - 1) // D
    B = b**j * P**2
    Y = (U * b**tau - 1) * B
    Z = Y + B
    for origin, drift, width in ((Y - B, d - 2, B), (Y, d - 1, B),
                                 (Z, d2, B * b**tau)):
        for x in (0, 1, P - 1, P, width - 1):
            assert e + s(origin + x, b) == drift + s(x, b)
            tally["prefix checks"] += 1


def selection(tally):
    # 0 is acceptable and small, 1 is in the invariant range, 2 is bad.
    for a in product(range(3), repeat=9):
        if all(x == 0 or y == 1 for x, y in zip(a, a[1:])):
            assert a.count(2) <= 1
            tally["selection words"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for g in range(1, 8):
        for w in product(range(3), repeat=g):
            schedule(7, w, counts)
    selection(counts)
    for b in range(4, 13):
        h = 2 if b >= 9 else 3
        P = b**h
        for a in (-1, 0, 1, 2, (b - 1), 2 * (b - 1)):
            for x in (0, 1, b, P // 3, P - 1, P, P + h):
                total = 0
                start = P**2 + x
                pos = x
                for j in range(2):
                    pos, n = cross(b, h, a, j, pos, counts)
                    total += n
                d0 = P - (b - 1) * h - a - 1
                check = start
                for _ in range(total):
                    check += s(check, b) + d0
                assert check == b**2 * P**2 + pos
                counts["two consecutive blocks"] += 1
            if P - (b - 1) * h - a > 3 * (b - 1):
                placement(b, h, 2, a, counts)
    print(dict(counts))
