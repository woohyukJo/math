"""Integer examples for independent digit slots and gap folding.

Run with Python 3.8+ and no dependencies. The illustrative b-adic folds
reposition the pair at each step. The final section instead follows two
actual river orbits with one fixed drift and no repositioning.
"""

from math import gcd


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def s(b, x):
    require(b >= 2 and x >= 0, b, x)
    total = 0
    while x:
        x, digit = divmod(x, b)
        total += digit
    return total


def slot_size(b, a):
    """Choose R with delta_1 congruent to one modulo b."""
    require(a and all(v > 0 for v in a) and gcd(a[0], b) == 1, b, a)
    D = b - 1
    first = 1 + s(b, a[0] - 1)
    tail = sum(s(b, v) for v in a[1:])
    R = (tail + first) // D + 1
    while b**R < a[0]:
        R += 1
    R += (-1 - first - R) % b
    period = b ** (R + 1)
    # The n+1 candidate pairs span less than a slot at every multiplier.
    f = R + 1
    while b**f <= max(a) * (len(a) + 1) * period:
        f += 1
    return R, f


def slot(b, a, q):
    """Return v and digit differences for the switch from v+1 to v."""
    require(len(a) == len(q) and all(x >= 0 for x in q), a, q)
    R, f = slot_size(b, a)
    period, width = b ** (R + 1), b**f
    v0 = (b**R - 1 - q[0]) * pow(a[0], -1, period) % period
    # At most one of these disjoint pairs can straddle a boundary
    # for each multiplier, regardless of the size of its q.
    for skip in range(len(a) + 1):
        v = v0 + skip * period
        require(0 <= v < v + 1 < width, b, f, v)
        low = [z + c * v for c, z in zip(a, q)]
        high = [x + c for x, c in zip(low, a)]
        if all(x // width == y // width for x, y in zip(low, high)):
            break
    else:
        raise AssertionError("all candidate pairs rejected")
    require(low[0] % period == b**R - 1, b, R, v)
    delta = [s(b, x) - s(b, y) for x, y in zip(low, high)]
    expected = (b - 1) * R - 1 - s(b, a[0] - 1)
    require(delta[0] == expected and gcd(b, expected) == 1, b, a, delta)
    require(expected > sum(s(b, c) for c in a[1:]), b, a, delta)
    partial = 0
    for change, c in zip(delta, a):
        require(change >= -s(b, c), b, c, change)
        partial += change
        require(partial > 0, b, delta)
    return v, delta, skip


def feedback(b, a, q, v, delta):
    """Choose C_i so the baseline path has zero low suffix at every i."""
    require(min(q) > 0, q)
    baseline = [s(b, z + c * (v + 1)) for c, z in zip(a, q)]
    # If no carry leaves the suffix, the running difference obeys
    # g' = g + delta_i + s_b(g). Choose t to fit every such g.
    expected = [0]
    for inc in delta:
        g = expected[-1]
        expected.append(g + inc + s(b, g))
    t = 1
    while b**t <= max(sum(baseline), max(expected)):
        t += 1
    B = b**t
    C = [z * B - sum(baseline[:i]) for i, z in enumerate(q)]
    require(min(C) >= 0, C)

    def path(U):
        totals = [0]
        for i, c in enumerate(a):
            Y = C[i] + c * B * U + totals[-1]
            require(Y // B == q[i] + c * U, b, i, "carry escaped")
            totals.append(totals[-1] + s(b, Y))
        return totals

    after, before = path(v), path(v + 1)
    actual = [x - y for x, y in zip(after, before)]
    require(actual == expected and min(actual[1:]) > 0, actual, expected)
    return t, actual[1:]


def check_slots():
    for b in (2, 3, 4, 6, 10, 12, 15, 18, 25, 30):
        a = (b**3 + b + 1, b - 1, b**2, 2 * b + 3, 1, b**2 - 1)
        R, f = slot_size(b, a)
        period, width = b ** (R + 1), b**f
        q1 = b ** (f + 2) + 13
        v0 = (b**R - 1 - q1) * pow(a[0], -1, period) % period
        # Deliberately block the first n-1 candidates at different indices.
        q = (q1,) + tuple(width - c * (v0 + i * period + 1)
                          for i, c in enumerate(a[1:]))
        v, delta, skip = slot(b, a, q)
        require(skip == len(a) - 1, b, skip)
        t, totals = feedback(b, a, q, v, delta)
        print(f"slot b={b:2} R={R:3} f={f:3} skip={skip} t={t} "
              f"delta={delta} cumulative={totals}")
        # Attain every negative lower bound at once as a separate test.
        worst = (q1,) + tuple(width - c * v0 for c in a[1:])
        v, delta, skip = slot(b, a, worst)
        require(skip == 0 and delta[1:] == [-s(b, c) for c in a[1:]], b, delta)
        feedback(b, a, worst, v, delta)
        slot(b, a, (0, 1, 2, b**(3 * f), 11, 10**60))


def split(b):
    D = b - 1
    part = D & -D
    return part.bit_length() - 1, D // part


def fold(b, gap, A):
    """Apply one exact fold at an independently selected boundary."""
    D = b - 1
    require(gap > 0 and A > 0 and A % b, b, gap, A)
    cost = gap + 1 + s(b, gap - 1)
    R = (cost + D - 1) // D
    h = D * R - cost
    power = b**R
    require(gap <= power and 0 <= h < D and (h + 2 * gap) % D == 0,
            b, gap, R, h)
    x = A * power - 1
    y = x + gap
    require(y + s(b, y) - x - s(b, x) == -h, b, gap, A, R, h)
    return h


def check_folds():
    count = 0
    for b in range(2, 101):
        alpha, m = split(b)
        for multiple in range(1, 25):
            gap = multiple * m
            for j in range(max(1, alpha)):
                gap = fold(b, gap, (j + 1) * b + 1)
                require(gap % m == 0, b, multiple, j)
                if gap == 0:
                    break
            require(gap == 0, b, multiple)
            count += 1
    print(f"Folded {count} gaps in at most max(1, v2(b-1)) steps.")


def fixed_drift(b, drift):
    """Compute the two actual orbits, checking the formula at each time."""
    alpha, m = split(b)
    D = b - 1
    require(alpha >= 2, b)
    x, y = D, D + m
    pairs = [(x, y)]
    for i in range(1, alpha + 1):
        x, y = x + s(b, x) + drift, y + s(b, y) + drift
        pairs.append((x, y))
        require(x - y == D - 2**i * m, b, drift, i, x, y)
        if m > 1 or i < alpha:
            offset = drift * (2**i - 1)
            require((x, y) == (2 * D + offset, D + 2**i * m + offset),
                    b, drift, i, x, y)
        if i < alpha:
            require(x // b == y // b + 1 and x < b**2, b, drift, i)
    require(x == y and all(u != v for u, v in pairs[:-1]), b, drift)
    return pairs


def check_rivers():
    # If m>=3 and 2<=d<=m the two leading digits are 2 and 1
    # throughout times 1,...,alpha-1. The difference doubles minus D.
    # For m=1 and alpha>=4, d=3 changes both leading digits by one
    # at time alpha-1. The difference still obeys the same recursion.
    count = 0
    for alpha in range(2, 12):
        for m in range(1, 22, 2):
            b = 1 + m * 2**alpha
            drifts = range(2, m + 1) if m > 1 else ({2: 2, 3: 4}.get(alpha, 3),)
            for d in drifts:
                fixed_drift(b, d)
                count += 1
    print(f"Verified {count} fixed-drift examples.")
    for b, d in ((5, 2), (9, 4), (13, 2), (17, 3), (25, 3), (49, 2)):
        print(f"river b={b:2} d={d}: {fixed_drift(b, d)}")


if __name__ == "__main__":
    check_slots()
    check_folds()
    check_rivers()
    print("All steering checks passed.")
