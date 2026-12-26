"""Exact first hits and the inverse equation, on short illustrative paths.

The finite runs do not assume that their coefficients or speeds are critical.
The descent identities are checked whenever a last-interval segment exists.
"""


def s(x, b):
    assert x >= 0
    v = 0
    while x:
        x, r = divmod(x, b)
        v += r
    return v


def odd_part(d):
    while d % 2 == 0:
        d //= 2
    return d


def inverse_children(b, q, a, v, u, prev, tag):
    """Positive-clock predecessors for the exact rule, modulo b-1."""
    D = b - 1
    m = odd_part(D)
    g = D // m
    C = 1 - q - a - D * v
    target = prev - C + s(u - q, b)
    assert u > 0 and u % q == 0 and tag % g == 0
    if target < 0:
        return []
    phase = g * ((tag // g) * pow(2, -u // q, m) % m)
    digits = 1
    while b**digits <= target:
        digits += 1
    residue = (u + a - q - 1 - phase) % D
    lo = max(0, target - D * digits)
    start = lo + (residue - lo) % D
    return [z for z in range(start, target + 1, D)
            if z + s(z, b) == target]


def trial(b, q, a, v, p, h=3):
    D = b - 1
    L, B = b**h, b**(h - v)
    P, T = L // b, B // b
    x = (p - a + q) % D
    t = 0
    values = [x]
    while 0 <= x < L and t < B:
        x += s(x, b) + a - s(t, b)
        values.append(x)
        t += q
    if x < L:
        return 0, 0, 0
    tag = p * pow(2, B // q, D) % D
    tau = B - t
    prev = L - 1 - x
    assert (tau - prev + a - q - 1) * pow(2, tau // q, D) % D == tag
    forks = 0
    for i in range(len(values) - 2, -1, -1):
        u = B - i * q
        z = L - 1 - values[i]
        children = inverse_children(b, q, a, v, u, prev, tag)
        assert z in children
        forks += len(children) > 1
        prev = z

    X, Y = B - T, L - P
    if t <= X or values[-2] < Y:
        return 1, 0, forks
    i = len(values) - 2
    while i > X // q and values[i - 1] >= Y:
        i -= 1
    rotated = p * pow(2, X // q, D) % D
    assert rotated * pow(2, T // q, D) % D == tag
    for k in range(i, len(values) - 1):
        y, u = values[k] - Y, k * q - X
        assert 0 <= y < P and 0 <= u < T
        assert (y - u + a - q) % D == rotated * pow(2, u // q, D) % D
        assert y + s(y, b) + a - s(u, b) == values[k + 1] - Y
    assert T - (t - X) == tau and x - Y - P == x - L
    return 1, 1, forks


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    count = hits = descents = forks = 0
    for b in range(3, 14):
        D = b - 1
        for q in {1, b}:
            for a in {q - 1, q, q + 1, q + D}:
                for v in (-1, 0, 1):
                    for p in range(0, D, D // odd_part(D)):
                        hit, descent, fork = trial(b, q, a, v, p)
                        count += 1
                        hits += hit
                        descents += descent
                        forks += fork
    assert 0 < descents < hits < count and forks
    print("Paths", count, "first hits", hits, "last intervals", descents,
          "inverse nodes with multiple children", forks)


if __name__ == "__main__":
    run()
