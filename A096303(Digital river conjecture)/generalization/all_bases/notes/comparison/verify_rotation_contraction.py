"""Integer certificate for the cycle-independent finite width estimates.

At level j, M_j(2**(-k)) has reciprocal log bound z[k]/100.
All rounded operations below weaken an upper bound or a lower bound.
"""
from fractions import Fraction


def log_bounds():
    # log 2 = 2 atanh(1/3), with a geometric tail.
    low = 2 * (Fraction(1, 3) + Fraction(1, 81))
    high = low + Fraction(2, 5 * 3**5) * Fraction(9, 8)
    assert Fraction(69, 100) < low < high < Fraction(70, 100)
    assert 2 * high * Fraction(70, 100) < 1


def step(m, z):
    assert len(z) == m + 1 and z[0] >= 70
    gain = max(1, (z[m] // 100).bit_length() - 1)
    new_m = m + gain
    new_z = []
    for k in range(m + 1):
        # For all l < k-1 the length ratio is at least 2**(k-l-1).
        best = max(((k - l - 1) * z[l] for l in range(k - 1)), default=0)
        new_z.append(max(70, 69 * best // 100 - 200))
    # Beyond k=m the previous width bound limits the usable scale.
    new_z.extend([new_z[-1]] * (new_m - m))
    return new_m, new_z


def certificate(n):
    log_bounds()
    m, z = 0, [70]
    values = [0]
    for _ in range(n):
        m, z = step(m, z)
        values.append(m)
    return values


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    table = certificate(48)
    assert [table[j] for j in (8, 12, 16, 20, 24, 32, 40, 48)] == [8, 12, 17, 28, 54, 225, 665, 1458]
    print([(j, table[j]) for j in (8, 12, 16, 20, 24, 32, 40, 48)])
