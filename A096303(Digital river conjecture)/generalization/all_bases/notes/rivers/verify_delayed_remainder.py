"""Integer identities for DelayedRemainder.md, with small surrogate slots."""
from math import gcd
from random import Random
from verify_double_fold import step, weight


def valuation(b, n):
    assert n > 0
    order = 0
    while n % b == 0:
        n //= b
        order += 1
    return order


def test():
    rng = Random(619540)
    counts = [0, 0, 0]
    for b in range(2, 20):
        D = b - 1
        t, L = 10, 2
        q0 = t + L + 5
        p = b ** L + 1
        W = 1 + b * ((-p) % D)
        Z = p * b ** t + W
        assert Z % b == 1 and Z % D == 1 % D and gcd(b * D, Z) == 1
        # Moderate exponents suffice to separate the fields in (5)-(7).
        r, n, g = 300, 290, 150
        P = b ** r
        C0 = 7 * D + rng.randrange(D)
        clocks = {}
        for u in (2 * q0, 2 * q0 + 1, 2 * q0 + 3):
            C = D * n - D * u - C0
            d = Z * P - C
            assert (d - 1 - C0) % D == 0
            residues = (0, 1, 2, Z - 1, rng.randrange(Z), rng.randrange(Z))
            for a in residues:
                w0 = D * (((b ** n - a) * pow(b ** g * D, -1, Z)) % Z)
                assert 0 <= w0 < D * Z and w0 % D == 0
                j0 = u - weight(w0, b) // D
                assert j0 >= q0
                w = w0 + b ** q0 * Z * (b ** j0 - 1)
                assert 0 < w < b ** (8 * q0)
                assert weight(w, b) == D * n - C - C0
                I, rem = divmod(b ** n - b ** g * w - a, Z)
                assert rem == 0 and I > 0
                counts[0] += 1
                for j in (1, 2, b, b + 1, b ** 2, b ** 3 - 1, b ** 70 - 13):
                    i = I - j
                    A = a + i * Z
                    H = weight(A, b) - C
                    assert H == C0 - weight(j * Z - 1, b)
                    assert valuation(b, A) == valuation(b, j)
                    if j * W < b ** t:
                        assert H == C0 - weight(j * p, b) - weight(j * W - 1, b)
                        assert H == C0 - weight(j - 1, b) - (
                            weight(j * p, b) - weight(j, b) + weight(j * W, b))
                    counts[1] += 1
                    for y in (-2 * D * r, -b, -1, 0, 7, 40):
                        new = step(b, A * P + y, d) - (A + Z) * P
                        if y >= 0:
                            expected = y + weight(y, b) + H
                        else:
                            expected = y + D * r - 1 + D * valuation(b, j) - weight(-1-y, b) + H
                        assert new == expected
                        # All tracks and all three drifts use the same map.
                        assert clocks.setdefault((j, y), new) == new
                        counts[2] += 1
        # The carry in the high part of jZ-1 can change a stride by one.
        v = t // 8
        for j in (b ** 40, b ** 60 - 3, b ** 75 + 7):
            values = [((j - i) * Z - 1) // b ** t for i in range(b ** v + 1)]
            dec = [s - t0 for s, t0 in zip(values, values[1:])]
            assert set(dec) <= {p, p + 1} and dec.count(p + 1) <= 1
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Remainders, clock identities and signed updates", test())
