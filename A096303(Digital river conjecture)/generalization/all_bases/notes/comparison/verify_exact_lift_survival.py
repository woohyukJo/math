"""Finite coordinate checks for ExactLiftSurvival.md, with no threshold claim."""

from math import gcd


def digits(x, b):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def check_chain():
    samples = 0
    for b in range(4, 25):
        D = b - 1
        P = b**2
        for K in (0, 1, D, b + 1, b**2 - 1):
            weight = digits(K, b) + 1
            for u in (1, 2, 4, 6):
                end = (K * b**u + 1) * P
                for v in range(u):
                    start = (K * b**u + b**v) * P
                    assert start == end
                    length = D * b**v * P
                    end = start + length
                    for digit in range(D):
                        step = b**v * P
                        for tail in (0, 1, step // 2, step - 1):
                            t = digit * step + tail
                            assert digits(start + t, b) == weight + digits(t, b)
                            samples += 1
                assert end == (K + 1) * b**u * P
    return samples


def check_phases():
    # Exhaust the abstract transition at a cut, including the optional
    # first repetition and both possible choices at the next normalization.
    samples = 0
    for g in range(1, 16):
        for raw in range(g):
            for lead in (0, 1):
                for extra in range(2 * g + 1):
                    r = (raw + lead) % g
                    for last_row, next_lead in ((-1, 1), (0, 0), (0, 1)):
                        new_raw = (raw + lead + extra + last_row) % g
                        new = (new_raw + next_lead) % g
                        gain = extra + (last_row == 0 and next_lead == 1)
                        assert new == (r + gain) % g
                        samples += 1
    return samples


def check_orbits():
    exits = [0, 0]
    repetitions = changes = 0
    for b in range(4, 17):
        D, m = b - 1, odd_part(b - 1)
        if m == 1:
            continue
        h, j = 2, 0
        P, N = b**h, D * b ** (h + j)
        # The sample size is small. Only use physical charts in range.
        for A in (D, 2 * D):
            d = P - D * h - A
            assert d > 0
            for x in (0, 1, D, P // 3, P - 1, P, P + D):
                i, w, X = 0, P - 1 - x, x
                p = -(x + d) % D
                count = 0
                while X < N * P:
                    assert -P <= w < P
                    assert X == (i + 1) * P - 1 - w
                    assert (w - i + A - 1 - pow(2, i + count, D) * p) % D == 0
                    direct = X + digits(X, b) + d
                    old = w
                    if w < 0:
                        w += D * h + A - digits(i + 1, b) - digits(-1 - w, b)
                        i += 1
                    else:
                        w += digits(w, b) + A - digits(i, b)
                        if w >= P:
                            w -= P
                            count += 1
                            repetitions += 1
                        else:
                            i += 1
                    changes += (old < 0) != (w < 0)
                    X = (i + 1) * P - 1 - w
                    assert X == direct
                assert i in (N - 1, N)
                exits[i - N + 1] += 1
                offset = X - N * P
                assert offset == ((-1 - w) if i == N - 1 else (P - 1 - w))
                assert (offset + d + pow(2, i + count, D) * p) % D == 0
                if gcd(p, m) == 1 and i == N - 1:
                    assert (2 * (offset + d) + pow(2, N + count, m) * p) % m == 0
    assert min(exits) > 0 and repetitions > 0 and changes > 0
    return exits, repetitions, changes


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Chained-interval identities", check_chain())
    print("Normalized cut identities", check_phases())
    print("Exit types, repetitions, sign changes", check_orbits())
