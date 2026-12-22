"""Finite arithmetic in AffineMixing and AffineWindows.

The cuts here have small, explicit lengths. The test exercises the
possible zero coefficient at an intermediate input. It does not test an
asymptotic error estimate or certify infinite separation.
"""

from collections import Counter
from random import Random


def check(condition, *info):
    if not condition:
        raise AssertionError(info)


def digit_sum(b, x):
    check(x >= 0, x)
    value = 0
    while x:
        x, t = divmod(x, b)
        value += t
    return value


def path(b, start, drift, length):
    values = [start]
    for _ in range(length):
        x = values[-1]
        values.append(x + digit_sum(b, x) + drift)
    return values


def cuts(b, c, r, d0, x0, parameter, length, counts):
    # Direct orbit, independent of the decomposition.
    d = d0 + r * parameter
    x = x0 + c * parameter
    actual = path(b, x, d, length)
    slopes = [c + i * r for i in range(length)]
    base = [x0 + i * d0 for i in range(length)]
    inputs = actual[:length]
    for power in (60, 28, 14):
        modulus = b**power
        low, high = [], []
        missing = 0
        for i, (const, a) in enumerate(zip(base, slopes)):
            start = const + a * parameter
            q0, rem = divmod(start, modulus)
            carry, residue = divmod(rem + missing, modulus)
            check(carry in (0, 1), power, missing)
            if a == 0:
                counts[power, carry] += 1
            # Subtract the *chosen* quotient. The remainder before
            # adding the still missing feedback may now be negative.
            q = q0 + carry
            signed = start - q * modulus
            check(signed + missing == residue, b, power, i)
            if signed < 0:
                counts["negative"] += 1
            high.append(q)
            low.append(residue)
            missing += digit_sum(b, inputs[i])
        # Rebuild the recurrence from the new constant terms.
        feedback = 0
        for i, a in enumerate(slopes):
            base[i] += feedback - modulus * high[i]
            feedback += digit_sum(b, high[i])
            predicted = base[i] + a * parameter + sum(digit_sum(b, z) for z in low[:i])
            check(predicted == low[i] == actual[i] % modulus, b, power, i)
            counts["residues"] += 1
        inputs = low
    counts["paths"] += 1


def main():
    rng = Random(20261222)
    counts = Counter()
    for b in (2, 3, 4, 5, 6, 8, 10, 12, 18, 30):
        for r in (1, b, 2*b+1):
            d0 = b**20 + 901
            for c in (-3*r, -r, -2*r-1, r, 3*r+1):
                for _ in range(10):
                    u = rng.randrange(b**21)
                    x0 = b**67 + rng.randrange(b**56)
                    cuts(b, c, r, d0, x0, u, 8, counts)
            # At input one the affine term is constant and arbitrarily
            # near a power. Sample both sides of each carry decision.
            for offset in (0, 1, 8, 25, 80, 120, 300, 500, 800, 1500, 4000):
                for power in (60, 28, 14):
                    x0 = b**65 + b**power - offset - d0
                    u = rng.randrange(b**20)
                    cuts(b, -r, r, d0, x0, u, 8, counts)
    for power in (60, 28, 14):
        check(counts[power, 0] and counts[power, 1], power, counts)
        print("cut", power, "at zero slope, no carry / carry:",
              counts[power, 0], counts[power, 1])
    print(counts["paths"], "paths,", counts["residues"], "reconstructed residues,",
          counts["negative"], "negative intermediate remainders")


if __name__ == "__main__":
    main()
