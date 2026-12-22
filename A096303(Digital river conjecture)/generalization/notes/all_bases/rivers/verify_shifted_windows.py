"""Finite examples for ShiftedWindows.md. Run with Python, without -O."""

from fractions import Fraction
from math import gcd
from random import Random


def digit_sum(x, b):
    assert x >= 0
    total = 0
    while x:
        x, digit = divmod(x, b)
        total += digit
    return total


def scale(n, b):
    N = 1
    while N < 100 * n**3:
        N *= b
    # n.bit_length() is ceil(log_2(n+1)), also for n a power of two.
    return N * b**n.bit_length()


def groups(b, n, C):
    """Return (member set, P, floor(u_*), Delta) for each group."""
    N = scale(n, b)
    M = N**12
    for j in range(1, n + 1):
        h = (j * C + M // 2) // M
        if abs(j * C - h * M) <= N**2:
            ratio = Fraction(h, j)
            break
    else:
        for i in range(1, n + 1):
            h = ((C + M * N**3 - 1) // (M * N**3) + 1) * N**3
            yield {i}, M, (M * h - C) // i, N
        return

    q = ratio.denominator
    q0 = q
    while gcd(q0, b) != 1:
        q0 //= gcd(q0, b)
    P = N**8
    assert N % (q // q0) == 0
    p = (ratio.numerator * N**4) // (q // q0)
    assert p % (N**3) == 0
    bins = {}
    for i in range(1, n + 1):
        u = i
        while gcd(u, q0) != 1:
            u //= gcd(u, q0)
        bins.setdefault((i // u, u % q0), set()).add(i)
    for (g, u), members in bins.items():
        v = next(v for v in range(1, q0 + 1) if (v * N**3 * u + p) % q0 == 0)
        yield members, P, (v * N**3 * P) // (g * q0), N**3


def guard(a, n, G):
    return next(v for v in range(G)
                if all((a + i * v) % G < G - n - 1 for i in range(1, n + 1)))


def switch(b, n, C, rng):
    N = scale(n, b)
    S, G = N**17, N**2
    a, A = rng.randrange(G), rng.randrange(G)
    v, V = guard(a, n, G), guard(A, n, G)
    X = a + G * (C + S * A)

    def block(u):
        assert 0 <= u < S
        return v + G * (u + S * V)

    seen = set()
    for members, P, u, delta in groups(b, n, C):
        assert not seen.intersection(members)
        seen.update(members)
        minus, plus = u - delta, u + delta
        before = [block(minus + P * N), block(plus + P * b * N)]
        after = [block(plus + P * N), block(minus + P * b * N)]
        for i in range(1, n + 1):
            for carry in range(i + 1):
                initial = [X + carry, X + (i - carry)]
                old = [z + i * d for z, d in zip(initial, before)]
                new = [z + i * d for z, d in zip(initial, after)]
                assert all(x // (S * G**2) == y // (S * G**2)
                           for x, y in zip(old, new))
                change = sum(digit_sum(y, b) - digit_sum(x, b)
                             for x, y in zip(old, new))
                assert change == (b - 1) * int(i in members)
    assert seen == set(range(1, n + 1))


def fold(b, x, y):
    D = b - 1

    def F(z):
        return z + digit_sum(z, b)

    g = F(y) - F(x)
    assert g > 0 and g % D == 0
    r, remainder = divmod(g + 1 + digit_sum(g - 1, b), D)
    assert remainder == 0 and b**r > g - 1
    length = 2 * D * b**r
    start = b**21 + 17
    for target in range(D):
        A = (start + 1 + F(x) + b**r - 1) // b**r
        A += (target + 1 + F(x) - A) % D
        if A % b == 0:
            A += D
        d = A * b**r - 1 - F(x)
        assert d % D == target and start <= d < start + length
        assert F(F(x) + d) == F(F(y) + d)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    rng = Random(1729)
    n = 8
    count = 0
    for b in range(2, 19):
        N = scale(n, b)
        M = N**12
        for C in (0, N**17 - 1, M // (n + 1), rng.randrange(N**17)):
            switch(b, n, C, rng)
            count += 1
        for q in range(1, n + 1):
            C = (rng.randrange(N**5 - 2) + 1) * M + M // q
            switch(b, n, C - 1, rng)
            switch(b, n, C + 1, rng)
            count += 2
        fold(b, b**12, b**12 + 2 * (b - 1))
    print(f"{count} digit patterns and 17 two-step examples passed.")


if __name__ == "__main__":
    main()
