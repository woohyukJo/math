"""Exact finite part of the nonzero-phase speed bound.

The width of the table is fixed. This tests a crossing cost and the
geometric tail estimate, not individual instances of river coalescence.
"""
from fractions import Fraction as F


def parameter(b):
    return 1 - F(3, 2 * (b + 2))


def gap(b):
    D = b - 1
    r = parameter(b)
    assert D * (1 - r) >= r
    a, c = r.numerator, r.denominator
    L = (1 - r ** b) / (1 - r)
    # Compute C up to b**2 and all finite suprema using one
    # common denominator. Values of any omitted terms are bounded below.
    last = 7
    size = max(b * b, (last + 3) * D + 1)
    span = 12 * b
    unit = (a * c) ** span
    power = [a ** (span + i) * c ** (span - i)
             for i in range(-span, span + 1)]
    weights = [0] * size
    for i in range(1, size):
        weights[i] = weights[i // b] + i % b
    top = max(weights)
    assert top <= 3 * D
    jumps = [k + int(k % D == 1) for k in range(span)]
    costs = [0] * size
    for t in range(1, size):
        best = costs[t - 1] + power[span + weights[t - 1] - 1]
        for k in range(2, t + 1):
            assert k < span
            # The jump cost alone bounds this and every longer jump.
            if power[span + top + 1 - k] >= best:
                break
            v = costs[t - k] + power[span + weights[t - k] + 1 - jumps[k]]
            if v < best:
                best = v
        costs[t] = best
    B2 = F(costs[b * b - 1], unit)
    total = B2 - L
    for k in range(2, last + 1):
        limit = (k + 3) * D
        # H(t) >= r^(-t)-1, and its contribution increases faster
        # than the linear bound on C beyond this point.
        assert r ** (-3 * D) - r ** (D * k) > r ** (1 - D) + r * (k + 3)
        loss = 0
        for t in range(limit):
            guard = min(power[span + D * k - jumps[t + 1]],
                        power[span + D * k - t - 3] - power[span + D * k - 3])
            loss = max(loss, costs[t] - guard)
        total -= (L - 1) * F(loss, unit) / L ** (k - 1)
    k = last + 1
    total -= (r ** (1 - D) + k + 1 + 1 / (L - 1)) / L ** (k - 2)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    vals = [(gap(b), b) for b in range(3, 64) if (b - 1) & (b - 2)]
    value, base = min(vals)
    print("Radices checked", len(vals), "minimum at", base,
          "lower bound in millionths", (10**6 * value) // 1)
    assert value > F(1, 100)
