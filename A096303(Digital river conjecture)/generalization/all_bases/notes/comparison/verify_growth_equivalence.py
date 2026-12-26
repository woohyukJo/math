"""Check a translated upper-comparison path and some finite identities.

The examples use an ample coefficient, without locating the critical one.
No trajectory of the exact river is inferred from an upper-comparison path.
"""
from dataclasses import dataclass
from math import gcd


def digits(x, b):
    assert x >= 0
    z = 0
    while x:
        x, r = divmod(x, b)
        z += r
    return z


def valuation(x, b):
    assert x > 0
    z = 0
    while x % b == 0:
        x //= b
        z += 1
    return z


def odd_part(x):
    while x % 2 == 0:
        x //= 2
    return x


def period(m):
    k = 1
    while pow(2, k, m) != 1 % m:
        k += 1
    return k


@dataclass(frozen=True)
class Piece:
    b: int
    q: int
    a: int
    modulus: int
    phase: int
    h: int
    n: int
    j: int
    c: int
    offset: int
    states: tuple[int, ...]


def check(piece, extra_copies=0):
    """Check Section 7 and optionally replay translated copies directly."""
    b, q, a = piece.b, piece.q, piece.a
    assert b >= 3 and q >= 1 and b % q == 0
    D, m = b - 1, odd_part(b - 1)
    M = piece.modulus
    assert M in (D, m) and 0 <= piece.phase < M
    assert piece.phase % (M // m) == 0
    assert min(piece.h, piece.n, piece.j, piece.c) >= 1
    L, B = b**piece.h, b**piece.n
    t0 = piece.j * B + piece.offset
    dx, dt = piece.c * L, piece.c * B
    assert 0 <= piece.offset < B and piece.offset % q == 0
    assert dt % q == 0 and (dt // q) % period(m) == 0
    xs = piece.states
    assert len(xs) == dt // q + 1 and xs[-1] == xs[0] + dx
    negative = 0
    for k in range(extra_copies + 1):
        t = t0 + k * dt
        phase = piece.phase * pow(2, t // q, M) % M
        for i, z in enumerate(xs):
            x = z + k * dx
            assert x >= 0 and (x - t + a - q) % M == phase
            if i + 1 == len(xs):
                break
            if k == 0:
                row = t // B
                y = x - row * L
                assert -L <= y < L
                if y < 0:
                    assert valuation(row, b) <= valuation(piece.c, b)
                    negative += 1
            assert xs[i + 1] + k * dx <= x + digits(x, b) + a - digits(t, b)
            phase = phase * 2 % M
            t += q
    return negative


def example(b, q, M, p, h, n, offset):
    """Round the line of slope b**(h-n) down to its required phase."""
    m, D = odd_part(b - 1), b - 1
    c = period(m)
    L, B = b**h, b**n
    a = q * b**max(h - n, 0) + 2 * M + D * max(n - h, 0)
    states = []
    for t in range(B + offset, (c + 1) * B + offset + 1, q):
        x = t * L // B
        x -= (x - t + a - q - p * pow(2, t // q, M)) % M
        states.append(x)
    return Piece(b, q, a, M, p, h, n, 1, c, offset, tuple(states))


def check_cuts():
    count = 0
    for b in range(3, 30):
        ell = period(odd_part(b - 1))
        j = 1
        for l in range(1, 4):
            c = ell * b**l
            assert j + c < b**(l + 1) and j % b == 1
            for i in range(j + 1, j + c + 1):
                u = valuation(i, b)
                assert u <= valuation(c, b)
                assert valuation(i + 3 * c, b) >= u
                count += 1
            j += c
    return count


def check_floors():
    count = 0
    for b in range(3, 31):
        for M in {b - 1, odd_part(b - 1)}:
            for p in range(1, 4):
                A = b**p
                for d in range(M):
                    z = A + d
                    for k in range(1, 5):
                        w = z + k * M
                        assert z + digits(z, b) <= w + digits(w, b)
                        count += 1
    return count


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    pieces = negative = 0
    for b in range(3, 23):
        m = odd_part(b - 1)
        for M in sorted({m, b - 1}):
            for p in sorted({0, M // m % M, M - M // m}):
                for q in sorted({1, gcd(b, 2), b}):
                    for h, n in ((1, 1), (1, 2), (2, 1)):
                        for u in sorted({0, b**n - q}):
                            cert = example(b, q, M, p, h, n, u)
                            negative += check(cert, extra_copies=4)
                            pieces += 1
    assert negative > 0
    print("Pieces", pieces, "negative inputs", negative)
    print("Cut indices", check_cuts(), "lower cutoffs", check_floors())


if __name__ == "__main__":
    run()
