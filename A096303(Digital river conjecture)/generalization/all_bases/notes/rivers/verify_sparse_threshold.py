"""Finite identities for SublinearExponent.md and RowRegions.md."""
from random import Random


def digit_sum(x, b):
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def check_rows(b, rng):
    D = b - 1
    h = 6
    P = b ** h
    calls = returns = 0
    for _ in range(180):
        delta = rng.randint(-b, b)
        d = P - D * h - 1 + delta
        q = rng.randrange(b)
        j = rng.choice((0, 1, 2, P - 1, rng.randrange(P)))
        i = q * P + 1 + j
        for y in (-P, -P + 1, -4, -1, 0, D, D * h, rng.randrange(-P, 0)):
            x = i * P + y
            nxt = x + d + digit_sum(x, b)
            if y >= 0:
                yp = y + digit_sum(y, b) + digit_sum(i, b) - D * h - 1 + delta
            else:
                w = -1 - y
                assert (w - j - delta - q + x + d) % D == 0
                wp = w + digit_sum(w, b) + 1 - delta - q - digit_sum(j, b)
                yp = -1 - wp
                if wp >= P:
                    assert nxt == i * P - 1 - (wp - P)
                    assert (wp - P - j - delta - q + nxt + d) % D == 0
                    returns += 1
            assert nxt == (i + 1) * P + yp
            calls += 1
    return calls, returns


def check_small(b):
    total = 0
    for j in range(3):
        for A in range(-2, b // 2 + 1):
            for w in range(max(0, j + A)):
                x, t = w, 0
                while x >= 0:
                    assert j + t < b and x < b
                    x = x + digit_sum(x, b) + 1 - A - digit_sum(j + t, b)
                    t += 1
                    assert x == j + t + A + (1 << t) * (w - j - A)
                assert t <= (2 * b - 1).bit_length()
                total += 1
    return total


def check_records(b):
    D = b - 1
    h = 4 if b < 6 else 3
    P = b ** h
    # Toy costs, used for the exact identities only. No asymptotic
    # threshold or guarantee of crossing is needed in this check.
    delta = -1
    d = P - D * h - 1 + delta
    p = 2
    s = [digit_sum(x, b) for x in range(P + 1)]
    marks = [0]
    gap_count = 0
    for u in range(1, P):
        if s[u] <= p:
            marks.append(u)
        else:
            last = marks[-1]
            assert s[last] == p and s[u] == p + s[u - last]
            gap_count += 1
    records = {}
    checked = 0
    for x0 in range(0, P, max(1, P // 53)):
        x = x0
        record = None
        hit = False
        for i in range(P + 1):
            r = i * P - 1 - x
            if r >= 0:
                hit = True
            if hit and record is None and (i == P or s[i - 1] <= p):
                record = (i, x)
            if i == P:
                break
            X = x + digit_sum(x, b) + d
            if not hit:
                w = r + P
                if 0 <= w < P:
                    assert (i + 2) * P - 1 - X == w + s[w] + 1 - delta - s[i]
            elif 0 <= r < P:
                assert (i + 1) * P - 1 - X == r + s[r] + 1 - delta - s[i - 1]
            elif 0 <= -1 - r < P:
                y = -1 - r
                assert X - (i + 1) * P == y + s[y] + delta - 1 - s[P - 1 - i]
            x = X
        if record:
            assert records.setdefault(record, x) == x
            checked += 1
    return gap_count, checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(127343)
    cases = [check_rows(b, rng) for b in range(2, 39)]
    print("Row updates and restarts", [sum(col) for col in zip(*cases)])
    print("Small-depth repairs", sum(check_small(b) for b in range(32, 104)))
    records = [check_records(b) for b in range(2, 20)]
    print("Gap identities and recorded outputs", [sum(col) for col in zip(*records)])
