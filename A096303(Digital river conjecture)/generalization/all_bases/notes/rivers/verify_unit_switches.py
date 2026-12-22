"""Exact paired-block switches for unit multipliers in ShiftedWindows.md.

For 1 <= j <= n with gcd(j,b)=1 the change of digit sum is D=b-1 at
index j and zero before it. In the rational branch, later indices i
are changed precisely when i=j*u with u=1 mod q0. Thus even in this
branch every j>n/2 is isolated. Run this file without Python's -O flag.
"""

from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random


def digit_sum(x, b):
    assert x >= 0
    total = 0
    while x:
        x, r = divmod(x, b)
        total += r
    return total


def capacity(b, n):
    block = 1
    while block < 100 * n**3:
        block *= b
    return block * b**n.bit_length()


def approximation(b, n, N, C):
    """Return p, q0 for C = (p/q0) N^8 + eta, or None if separated."""
    M = N**12
    for j in range(1, n + 1):
        nearest = (j * C + M // 2) // M
        if abs(j * C - nearest * M) > N**2:
            continue
        ratio = Fraction(nearest, j)
        q = ratio.denominator
        q0 = q
        while gcd(q0, b) != 1:
            q0 //= gcd(q0, b)
        qs = q // q0
        assert N % qs == 0
        p = ratio.numerator * N**4 // qs
        assert p % (N**3) == 0 and gcd(p, q0) == 1
        assert abs(C * q0 - p * N**8) <= q0 * N**2
        return p, q0
    return None


def select(b, n, N, C, j):
    """Compute P, u_minus, u_plus, q0 and the search length (0 if separated)."""
    if not (1 <= j <= n and gcd(j, b) == 1):
        raise ValueError("The requested index must be in [1,n] and coprime to b.")
    data = approximation(b, n, N, C)
    d = N**3
    if data is None:
        P = N**12
        a = ((C + P * d - 1) // (P * d) + 1) * d
        center = (P * a - C) // j
        return P, center - N, center + N, None, 0

    p, q0 = data
    P = N**8
    # For primes dividing q0, coprimality is automatic since gcd(p,q0)=1.
    # For the remaining primes of j, q0*N^3 is invertible. One search over
    # j consecutive t therefore suffices, also for composite b and j.
    first = (p + q0 * d - 1) // (q0 * d)
    for t in range(1, j + 1):
        a = (first + t) * d
        numerator = q0 * a - p
        if gcd(numerator, j) == 1:
            break
    else:
        raise AssertionError("No coprime numerator")
    center = numerator * P // (q0 * j)
    assert a % d == 0
    return P, center - d, center + d, q0, t


def guard(a, G, n, seed):
    """Find one common digit guard, allowing every incoming carry 0..i."""
    for step in range(G):
        v = (seed + step) % G
        if all((a + i * v) % G < G - n - 1 for i in range(1, n + 1)):
            return v
    raise AssertionError("No guard found")


def example(b, n, j, C, rng):
    N = capacity(b, n)
    G, S = N**2, N**17
    assert 0 <= C < S
    P, left, right, q0, tries = select(b, n, N, C, j)
    assert S % (P * N**3) == 0
    assert 0 <= left < right < right + P * b * N < S
    A, a = (rng.choice([G - 1, rng.randrange(G)]) for _ in range(2))
    v = guard(a, G, n, rng.randrange(G))
    V = guard(A, G, n, rng.randrange(G))
    X = a + G * (C + S * A)
    L = G**2 * S

    def block(u):
        return v + G * (u + S * V)

    old = (block(left + P * N), block(right + P * b * N))
    new = (block(right + P * N), block(left + P * b * N))

    # Embed both copies amid arbitrary digits. The middle filler may
    # differ from the low and high fillers, as may the two incoming carries.
    filler = b**11

    def join(values, digits):
        low, mid, high = digits
        return low + filler * (values[0] + L * (mid + filler * (values[1] + L * high)))

    x = join((X, X), [rng.randrange(filler) for _ in range(3)])
    extra = [rng.randrange(filler) for _ in range(3)]
    d0, d1 = join(old, extra), join(new, extra)
    changed = []
    for i in range(1, n + 1):
        incoming = (a + i * v) // G
        lower = C + left * i + incoming
        upper = C + right * i + incoming
        assert lower % P and upper % P
        crosses = upper // P - lower // P
        expected = i == j if q0 is None else i % j == 0 and (i // j - 1) % q0 == 0
        assert crosses == int(expected)
        if crosses:
            assert (upper // P) % (N**3) == 0
        for carry in range(i + 1):
            assert (a + i * v + carry) // G == incoming
            for old_block, new_block in zip(old, new):
                assert (X + i * old_block + carry) // L == (X + i * new_block + carry) // L

        before, after = x + i * d0, x + i * d1
        # Check all three regions outside the two changed blocks.
        assert before % filler == after % filler
        assert (before // (filler * L)) % filler == (after // (filler * L)) % filler
        assert before // (filler * L)**2 == after // (filler * L)**2
        diff = digit_sum(after, b) - digit_sum(before, b)
        assert diff == (b - 1) * int(expected)
        if diff:
            changed.append(i)
    assert changed[0] == j
    if 2 * j > n:
        assert changed == [j]
    return q0, tries, changed


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks.")
    rng = Random(20261222)
    stats = Counter()
    examples = {}
    n = 12
    for b in range(2, 19):
        N = capacity(b, n)
        M = N**12
        patterns = [
            0, N**17 - 1, M // (n + 1), rng.randrange(N**17),
            *[(rng.randrange(N**5 - 2) + 1) * M + M // q + rng.choice([-1, 1])
              for q in range(2, n + 1)],
        ]
        for C in patterns:
            for j in range(1, n + 1):
                if gcd(j, b) != 1:
                    continue
                q0, tries, changed = example(b, n, j, C, rng)
                case = "separated" if q0 is None else "rational"
                stats[case] += 1
                stats["max_search"] = max(stats["max_search"], tries)
                if 2 * j > n:
                    stats["isolated_high"] += 1
                if q0 is not None and q0 > 1 and len(changed) > 1 and j > 1:
                    examples.setdefault("later_subset", (b, j, q0, changed))
                if q0 == 1 and len(changed) > 1 and j > 1:
                    examples.setdefault("all_multiples", (b, j, q0, changed))
                if 2 * j > n and q0 is not None:
                    examples.setdefault("high", (b, j, q0, changed))
    print(f"n={n}, bases 2..18, all checks passed")
    print(dict(stats))
    for case, (b, j, q0, changed) in examples.items():
        print(f"{case}: b={b}, j={j}, q0={q0}, changed={changed}")


if __name__ == "__main__":
    main()
