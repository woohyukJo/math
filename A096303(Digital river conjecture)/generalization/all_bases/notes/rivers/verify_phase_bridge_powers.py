"""Integer examples for PhaseBridgeDelay, Grid, Blocks and Powers.

These tests exercise digit formulas and the arithmetic of the counting
arguments. They do not assume that any sample coefficient is critical.
"""

from collections import Counter

from verify_single_drift import digits as s, order


def F(b, x):
    return x + s(b, x)


def clocks(b, counts):
    """Check translations through a complete series of changes of shift."""
    D = b - 1
    for high in (1, 2, 4):
        h = 7 + high
        P = b**h
        R = P // b ** (high + 1)
        pivot = 0
        while R > b:
            pivot += b**high * R
            assert order(b, pivot) == order(b, R) + high
            assert order(b, pivot - R) == order(b, R)
            assert pivot + R // b < P - P // b
            for k in range(order(b, R), h + 1):
                distance = b**k - pivot % b**k
                assert D * distance >= (D - 1) * b**k
                counts["pivot distances"] += 1
            for t in (0, 1, R - 1, pivot - R, pivot - 1, pivot, P - R - 1):
                power = order(b, t // R + 1)
                assert 1 + s(b, t) - s(b, t + R) == D * power
                counts["clock shifts"] += 1
            for j in (0, 1, 2, R // b - 1):
                C = pivot - R
                for z in (0, 1, R - 1):
                    assert s(b, C + z) - s(b, pivot + j) + 1 == (
                        s(b, z) - s(b, j) + high * D
                    )
                    assert s(b, C - 1 - z) - s(b, pivot + j) + 1 == (
                        D * order(b, C) - 1 - s(b, z) - s(b, j) + high * D
                    )
                    counts["boosted steps"] += 2
            R //= b


def physical_blocks(b, counts):
    """Follow full physical blocks, including repetitions and both exits."""
    D = b - 1
    h = 3 if b < 12 else 2
    P, H = b**h, D * h
    Q = P // b
    for j in range(1, min(4, D)):
        for A in (-1, 1, 2):
            drift = P - H - A - j
            assert drift > 0
            for x in (0, H, Q, P // 3, P - H, P, P + H):
                w, i, reps, steps = P - 1 - x, 0, 0, 0
                while x < P**2:
                    assert -P <= w < P and x == (i + 1) * P - 1 - w
                    assert (w - i + A + j - 1 + x + drift) % D == 0
                    if w < 0:
                        out = w + H + A + j - s(b, -1 - w) - s(b, i + 1)
                    else:
                        out = F(b, w) + A + j - s(b, i)
                    x = F(b, x) + drift
                    assert x == (i + 2) * P - 1 - out
                    if out >= P:
                        w = out - P
                        reps += 1
                        counts["repetitions"] += 1
                    else:
                        w = out
                        i += 1
                    steps += 1
                    counts["physical steps"] += 1
                    assert steps == i + reps
                assert x == (i + 1) * P - 1 - w
                assert (i == P - 1 and w < 0) or i == P
                counts["block exits"] += 1


def powers(b, counts):
    """Check the cut removed in the common list and every return formula."""
    D = b - 1
    for r in (2, 3, 4):
        B = b**r
        U = b ** (r - 1)
        C = B - U
        for t in (0, 1, U // 2, U - 1):
            assert s(b, C + t) == D + s(b, t)
            for x in (0, 1, U // 2, U - 1):
                assert F(b, C + x) - s(b, C + t) - C == F(b, x) - s(b, t)
                counts["prefix removals"] += 1
        for A in (-1, 1, 2):
            for Y in range(min(B, 6 * D * r + 1)):
                x = B - 1 - Y
                tau, digit_cost = None, 0
                for t in range(min(B - 1, 5 * D * r)):
                    if not 0 <= x < 2 * B:
                        break
                    out = F(b, x) + A - s(b, B + t)
                    if x < B:
                        z = B - 1 - x
                        assert B - 1 - out == F(b, z) - D * r + 1 - A + s(b, t)
                        if tau is None:
                            digit_cost += s(b, z) + s(b, t)
                        if out >= B:
                            if tau is None:
                                tau = t + 1
                                w = out - B
                                assert Y - tau * (D * r - 1) == (
                                    tau * A - 1 - w - digit_cost
                                )
                                counts["first returns"] += 1
                            else:
                                counts["additional returns"] += 1
                    else:
                        v = x - B
                        assert out - B == F(b, v) + A - s(b, t)
                        if out < B:
                            assert B - 1 - out <= s(b, t) + abs(A)
                            counts["later losses"] += 1
                    counts["local updates"] += 1
                    x = out
        for d in range(2, D + 1):
            E = d * U
            for t in (0, U - 1, U, E // 2, E - 1):
                assert s(b, t) + s(b, E - 1 - t) == s(b, E - 1)
                counts["terminal clocks"] += 1


def finite_grid(counts):
    """Find the smallest possible integer parts allowed by (3) and (4)."""
    for j in range(6):
        for M in (0, 3, 8):
            for N in range(1, 6):
                indices = [M + 1]
                for _ in range(N + 1):
                    indices.append(2 * indices[-1] + j + 1)
                for b in (indices[-1] + j + N + 3, 2 * indices[-1] + 10):
                    lower = 0
                    for i in range(indices[0], indices[-1] + 1):
                        if i > indices[0]:
                            lower += 2
                        # A coarse cell with an excessive units digit is
                        # skipped in its entirety up to the next multiple.
                        if s(b, lower) > i + j:
                            assert lower < b**2
                            lower += b - lower % b
                        assert s(b, lower) <= i + j
                        if i in indices:
                            assert lower >= indices.index(i) * b
                        counts["integer grid levels"] += 1


def dyadic(counts):
    for w in (3, 9, 16, 25):
        # Use binary exponents of h, L and the list value. Check the
        # excluded interval with base-two logarithms and C_b = 64.
        for a in (2 ** (w - 1), 3 * 2 ** (w - 2), 2**w - 2):
            assert 2 * a >= 2**w and a + 1 < 2**w
            for v in range(max(1, a - 12 * w), a + 10):
                if 2 ** max(0, 2 * (a - v)) <= a**16 and v <= a + 4:
                    assert -4 <= a - v <= 8 * w
                    counts["dyadic exclusions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    totals = Counter()
    for base in range(4, 19):
        clocks(base, totals)
        physical_blocks(base, totals)
        powers(base, totals)
    finite_grid(totals)
    dyadic(totals)
    assert totals["additional returns"] > 0
    print(dict(totals))
