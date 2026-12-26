"""Small arithmetic checks for PhaseBridgeSeveral and its subdivisions.

The tests check the shifted clock, non-overlap of the boosted input
cells, the integer-passage recurrence and rational summation. No
comparison coefficient is inferred from these calculations.
"""

from collections import Counter
from fractions import Fraction
from random import Random

from verify_single_drift import digits as s, order


def check_shifts(b, counts):
    D = b - 1
    Q = b**6
    for c in range(1, b):
        I = 0
        U = Q // b
        while U > 1:
            I += b * U
            B = I - c * U
            assert B > 0 and order(b, B) == order(b, U)
            assert order(b, I) == order(b, U) + 1
            assert (I // U) % (b * b) == b
            assert c * U // b < U
            assert I + c * U // b < (b - 1) * Q
            for z in (0, 1, U - 1, c * U // 2, c * U - 1):
                assert s(b, B + z) == s(b, B) + s(b, z)
                counts["boosted input digits"] += 1
            for j in (0, 1, U // b, U - 1):
                assert s(b, B + j) + c == s(b, I + j) + D
                counts["maximal shift reductions"] += 1
            for a in range(1, c + 1):
                assert order(b, I - a * U) == order(b, U)
                assert order(b, (b - 1) * Q - a * U) == order(b, U)
                counts["end orders"] += 2
            for t in (0, U + 1, I + 2 * U, 2 * Q + U - 1, b * Q - 1):
                cost = s(b, t // U) + c - s(b, t // U + c)
                assert cost >= 0 and cost % D == 0
                assert s(b, t) + c == s(b, t + c * U) + cost
                counts["multiple shifts"] += 1
            U //= b


def rebase(b, counts):
    """Subtract a time prefix as in (4) of PhaseBridgeSubdivisions."""
    D, Q, R = b - 1, b**3, b**2
    for i in range(1, b - 1):
        for n in range(2 * b):
            for t in (0, R - 1, (b - n % b) * R - 1):
                for x in (0, 1, Q - 1, Q, Q + 1):
                    gain = s(b, i * Q + x) - s(b, n * R + t)
                    bound = s(b, x) - s(b, t) + i - s(b, n)
                    assert gain <= bound
                    assert (i * Q - n * R - i + s(b, n)) % D == 0
                    if x < Q:
                        assert gain == bound
                    counts["rebased gains"] += 1


def check_potential(rng, rho, root, counts):
    K, B0 = root**rho, root**(rho + 1)
    theta = 1 - Fraction(1, 100 * rho)
    assert K >= 10 * rho**3
    for scale in (Fraction(1), Fraction(1, 3), Fraction(2, 9)):
        def barrier(d):
            return scale * Fraction(B0**rho, (K + d)**rho * 100 * rho**2)

        def potential(d):
            return (K + d) / ((rho + 1) * barrier(d))

        for _ in range(60):
            # A no-carry step uses the lower bound at the adjusted
            # parameter p-z. A carry step can restart the low digit.
            p = rng.randrange(1, K // 2)
            z = rng.randrange(p + 1)
            total = Fraction(0)
            carries = 0
            for _ in range(20):
                d = p - z
                jump = barrier(d)
                n = (jump.numerator + jump.denominator - 1) // jump.denominator
                before = potential(d) / potential(p)
                if n <= d and rng.randrange(5):
                    new_z = z + n + 1
                    changed = 0
                    assert potential(d) - potential(p + 1 - new_z) >= theta
                else:
                    new_z = rng.randrange(p + 2)
                    changed = 1
                after = potential(p + 1 - new_z) / potential(p + 1)
                charge = theta / (theta + potential(p))
                assert 0 <= after <= 1 and 0 <= before <= 1
                assert changed >= charge + (1 - charge) * (after - before)
                assert charge >= (1 - Fraction(1, 10 * rho)) / potential(p)
                total += charge
                carries += changed
                p, z = p + 1, new_z
                counts["potential steps"] += 1
            assert carries >= total - 1
            integral = ((1 - Fraction(1, 10 * rho)) * Fraction(rho + 1, rho)
                        * (barrier(p + 1) - barrier(B0 + 1)) - 1)
            assert integral >= (1 + Fraction(1, 2 * rho)) * barrier(p) - 2
            counts["integral bounds"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    generator = Random(196)
    for base in range(4, 31):
        check_shifts(base, tally)
        rebase(base, tally)
    for exponent, root in ((5, 7), (8, 4), (12, 3), (18, 2)):
        check_potential(generator, exponent, root, tally)
    print(dict(tally))
