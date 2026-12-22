"""Finite integer examples of a four-choice affine digit switch.

The final row is the target. The first coordinate is the only coordinate
translated. Block digits of signed values mean the least nonnegative
residue modulo the block capacity Q. Run this file without -O.
"""

from collections import Counter
from itertools import combinations
from math import gcd
from random import Random

from verify_uniform_windows import digit_sum, exponent


def valuation(a, b):
    """Largest nu such that b**nu divides a, allowing composite b."""
    assert a > 0 and b >= 2
    nu = 0
    while a % b == 0:
        a //= b
        nu += 1
    return nu


def dot(row, vector):
    assert len(row) == len(vector)
    return sum(x * y for x, y in zip(row, vector))


def parameters(rows, b):
    n = len(rows)
    width = len(rows[-1])
    A = rows[-1][0]
    assert n and b >= 2 and width >= 2 and A > 0
    assert all(len(row) == width and abs(row[0]) <= A for row in rows)
    for row in rows[:-1]:
        assert any(A * row[j] != row[0] * rows[-1][j] for j in range(1, width))

    # The larger bound over all minors also covers every required
    # determinant formed with the first column and the target row.
    largest = max(
        (abs(row[i] * other[j] - row[j] * other[i])
         for row, other in combinations(rows, 2)
         for i, j in combinations(range(width), 2)),
        default=0,
    )
    H = 1 + max(2, largest, max(sum(map(abs, row)) for row in rows))
    h = 4 * H
    M = b**exponent(b, 100 * b**3 * n * A * h)
    nu = valuation(A, b)
    Q = b**exponent(b, 100 * b**4 * n**2 * (1 + A)**3 * M**2)
    return H, h, M, nu, Q


def target_interval(b, A, H, h, M, nu):
    cut = b**(nu + 1) * M
    return b * cut, cut - A * h + H, cut - H


def safe(value, modulus, guard):
    residue = value % modulus
    return guard <= residue <= modulus - 1 - guard


def choose(rows, constants, b, rng):
    """Solve the last congruence before testing the earlier rows."""
    assert len(rows) == len(constants)
    H, h, M, nu, Q = parameters(rows, b)
    A = rows[-1][0]
    period, lower, upper = target_interval(b, A, H, h, M, nu)
    assert Q % period == 0
    g = gcd(A, period)
    step = period // g
    inverse = pow(A // g, -1, step)
    for attempt in range(1, 1001):
        w = tuple(rng.randrange(Q) for _ in rows[-1][1:])
        constant = constants[-1] + dot(rows[-1][1:], w)
        # Only residues equal to constant modulo g have a solution.
        first = lower + (constant - lower) % g
        assert first < upper
        wanted = rng.randrange(first, upper, g)
        u0 = (((wanted - constant) // g) * inverse) % step
        u = u0 + step * rng.randrange(Q // step)
        assert (constant + A * u) % period == wanted
        if u + M + h >= Q:
            continue
        point = (u, *w)
        values = [c + dot(row, point) for c, row in zip(constants, rows)]
        if not all(safe(p, Q, H + A * (M + h) + 1) for p in values):
            continue
        if not all(safe(p, M, H + A * h + 1) for p in values[:-1]):
            continue
        return point, attempt
    raise AssertionError("Example search exhausted")


def consecutive_digit_sums(start, H, b):
    """Enumerate exactly using the carry formula for incrementing by one."""
    weight = digit_sum(start, b)
    yield weight
    for value in range(start + 1, start + 2 * H + 1):
        weight += 1 - (b - 1) * valuation(value, b)
        yield weight
    assert weight == digit_sum(start + 2 * H, b)


def verify(rows, constants, b, point):
    """Test every integer carry in [-H,H] separately in each row."""
    H, h, M, nu, Q = parameters(rows, b)
    u, *w = point
    A = rows[-1][0]
    period, lower, upper = target_interval(b, A, H, h, M, nu)
    assert all(0 <= v < Q for v in point)
    assert u + M + h < Q
    choices = [(u + t, *w) for t in (0, h, M, M + h)]
    for i, (row, c) in enumerate(zip(rows, constants)):
        values = [c + dot(row, choice) for choice in choices]
        assert safe(values[0], Q, H + A * (M + h) + 1)
        target = i == len(rows) - 1
        if target:
            assert lower <= values[0] % period < upper
        else:
            assert safe(values[0], M, H + A * h + 1)
        # Equality of the extremal quotients implies no outgoing carry
        # changes anywhere in the closed interval, even at negative rows.
        quotient = values[0] // Q
        assert (min(values) - H) // Q == (max(values) + H) // Q == quotient
        blocks = [value - quotient * Q for value in values]
        sequences = [consecutive_digit_sums(value - H, H, b) for value in blocks]
        for z, weights in enumerate(zip(*sequences), start=-H):
            f0, fh, fM, fMh = weights
            assert f0 - fh - fM + fMh == (b - 1 if target else 0)
            if z in (-H, 0, H):
                assert weights == tuple(digit_sum((value + z) % Q, b) for value in values)
        assert z == H
    return len(rows) * (2 * H + 1)


def examples(b, rng):
    # Pure unit, radix multiple, proper factor for composite bases,
    # and a target whose valuation is two.
    factor = next((v for v in range(2, b) if b % v == 0), 1)
    for A in sorted({1, factor, b, b * factor, b**2}):
        # Some rows differ from a multiple of the target only in
        # the last coordinate. The first slopes include both extremes.
        rows = [(0, 0, -2), (-A, 1, 1), (A, 1, -1), (1, 0, 0), (A, 1, 0)]
        H, h, M, nu, Q = parameters(rows, b)
        large = b**1000
        yield rows, [0] * len(rows)
        yield rows, [-large, large + Q - 1, -Q + H, -M - h, 1 - Q]
        yield rows, [rng.randrange(-3 * Q, 3 * Q) for _ in rows]

    for n in (1, 3, 7):
        A = b + 1
        rows = [(A, 0, -3, 2)]
        while len(rows) < n:
            row = (rng.randrange(-A, A + 1), *(rng.randrange(-6, 7) for _ in range(3)))
            if any(A * row[t] != row[0] * rows[-1][t] for t in range(1, 4)):
                rows.insert(0, row)
        yield rows, [rng.randrange(-b**90, b**90) for _ in rows]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks.")
    rng = Random(20261224)
    counts = Counter()
    for b in range(2, 19):
        for rows, constants in examples(b, rng):
            point, tries = choose(rows, constants, b, rng)
            checks = verify(rows, constants, b, point)
            counts["switches"] += 1
            counts["row_carries"] += checks
            counts["max_attempts"] = max(counts["max_attempts"], tries)
            counts["max_valuation"] = max(counts["max_valuation"], valuation(rows[-1][0], b))
            if b == 6 and all(c == 0 for c in constants):
                H, h, M, nu, Q = parameters(rows, b)
                print(f"b={b}, A={rows[-1][0]}, nu={nu}, H={H}, "
                      f"mixed differences={[0] * (len(rows) - 1) + [b - 1]}")
    print("All affine checks passed for bases 2..18.")
    print(dict(counts))


if __name__ == "__main__":
    main()
