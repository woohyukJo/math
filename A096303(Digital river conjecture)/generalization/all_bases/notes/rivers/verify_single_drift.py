"""Exact finite checks for SingleDrift.md and GrowingStride.md.

The examples test identities and small words. They do not instantiate
the asymptotic bounds or substitute a finite search for the proof.
"""

from collections import Counter
from functools import lru_cache
from math import gcd


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


@lru_cache(None)
def chunks(b):
    length = 1
    while b**(length + 1) <= 8192:
        length += 1
    table = [0] * b**length
    for n in range(1, len(table)):
        table[n] = table[n // b] + n % b
    return table


def digits(b, n):
    require(n >= 0)
    table = chunks(b)
    s = 0
    while n:
        n, r = divmod(n, len(table))
        s += table[r]
    return s


def length(b, x):
    k = 0
    while x:
        k += 1
        x //= b
    return k


def order(b, n):
    require(n > 0)
    v = 0
    while n % b == 0:
        n //= b
        v += 1
    return v


def guard(b, cut, ell):
    B = b**ell
    require(B > 2 * b**2 * cut**2)
    a = (B // cut // b) * b + 1
    if a * cut <= B:
        a += b
    require((cut - 1) * a < B < cut * a and a % b == 1)
    return a, a * (B - 1)


def guard_checks(b, stats):
    D = b - 1
    for cut in (2, 3, b + 2, b**2 + 7, 129):
        ell = length(b, 2 * b**2 * cut**2)
        B = b**ell
        a, block = guard(b, cut, ell)
        for j in range(1, 2 * b * cut + 1):
            v = digits(b, j * block) - D * ell
            q, w = divmod(j * a, B)
            require(v >= 0 and v % D == 0)
            if w:
                require(v == digits(b, j * a - q - 1) + digits(b, q) - digits(b, j * a - 1))
            if j < cut:
                require(v == 0)
            if cut <= j < b * cut:
                require(1 <= q < b)
                if j % b == 1:
                    require(v >= D)
            if q == 1 and w:
                require(v == D * order(b, j * a - 1))
            stats["guards"] += 1


def primes(b):
    factors = []
    p = 2
    while b > 1:
        if b % p == 0:
            a = order(p, b)
            factors.append((p, a))
            b //= p**a
        p += 1
    return factors


def switch(b, j, cutoff):
    """Construct both strings of MultipleSums, §1, without factoring j."""
    ps = primes(b)
    exponents = [order(p, j) for p, _ in ps]
    k = j
    for (p, _), e in zip(ps, exponents):
        k //= p**e
    N = b**length(b, cutoff**2)
    u = (N - 1) // k
    K = 2 + max(e // a for e, (_, a) in zip(exponents, ps))
    stride = b**length(b, cutoff * N * (b**(K + 1) + 2))
    plus = minus = 0
    for mask in range(2**len(ps)):
        # Require ord_p(1+kL) = K*a-e-bit at each prime divisor p of b.
        L, step = 0, 1
        for i, ((p, a), e) in enumerate(zip(ps, exponents)):
            f = K * a - e - ((mask >> i) & 1)
            mod = p**(f + 1)
            rhs = (p**f - 1 - k * L) * pow(k * step, -1, mod) % mod
            L += rhs * step
            step *= mod
        z = u + L * N
        bit = bin(mask).count("1") % 2
        plus = plus * stride + z + bit
        minus = minus * stride + z + 1 - bit
    return plus, minus


def program(b, stats):
    """One of each slot type, with a positive, negative or zero adjustment."""
    D = b - 1
    N = b**max(1, length(b, 8))
    J0, J1 = N + 4, N + 7
    target = N + 1
    ell = length(b, 2 * b**2 * J1**2)
    _, pulse = guard(b, J0, ell)
    _, barrier = guard(b, J1, ell)
    plus, minus = switch(b, target, 2 * N)
    for p in (b, b + 3):
        stride = b**length(b, 2 * N)
        Cexp = length(b, stride * 2 * N * (max(pulse, p, plus, minus) + 2))

        def complement(z):
            return b**Cexp - 1 - stride * z

        outputs = []
        for d_j in (-1, 0, 1):
            slot = (plus if d_j < 0 else minus, complement(plus if d_j > 0 else minus))
            slots = (1, complement(p), complement(pulse), *slot, barrier)
            width = length(b, 2 * N * max(slots))
            W = sum(z * b**(width * i) for i, z in enumerate(slots))
            require(gcd(W, b) == 1)
            # Complementing pulse saves D*ell in its baseline. The later
            # barrier adds exactly this amount back up to its threshold.
            c0 = 3 * D * Cexp + 1
            t, K = 9 * width * len(slots), 2
            g = t // 3
            n = K * t + g
            Z = p * b**t + W
            v = b**g * W**K
            I, rem = divmod(p**K * b**n - v, Z)
            require(rem == 0 and v + J1 * W < b**t and J1 * W < b**g)
            C = D * n + digits(b, p**K - 1) - digits(b, W**K) - c0
            P = b**(n + t)
            drift = P * Z - C
            outputs.append(drift % D)
            for j in range(1, J1):
                i = I - j
                raw = digits(b, i * Z) - C
                predicted = (1 - digits(b, j - 1) + digits(b, j * pulse) - D * ell
                             + D * d_j * (j == target))
                require(raw == predicted, b, j, raw, predicted)
                require(order(b, i * Z) == order(b, j))
                # Use the erroneous split of the original scratch formula
                # only as a negative control.
                wrong = (digits(b, p**K - 1) + D * n - digits(b, v - 1)
                         - digits(b, j * p) - digits(b, j * W) - C)
                stats["wrong_split_rejected"] += wrong != raw
                stats["encoded"] += 1
                if j not in (1, target, J0, J1 - 1):
                    continue
                for y in (-b - 1, -1, 0, b + 1):
                    x = i * P * Z + y
                    actual = x + digits(b, x) + drift - (i + 1) * P * Z
                    if y >= 0:
                        expect = y + digits(b, y) + predicted
                    else:
                        expect = (y + D * (n + t) - 1 + D * order(b, j)
                                  - digits(b, -1 - y) + predicted)
                    require(actual == expect, b, j, y, actual, expect)
                    stats["signed"] += 1
        require(len(set(outputs)) == 1)


def increasing_words(b, stats):
    D = b - 1
    for p in range(1, 5):
        top = b**p
        # Exact minimum over all next states below the target. A rejected
        # branch that has reached the target no longer contributes.
        A = D * (3 + length(b, D * (p + 1)))
        mins = [2 * top] * (top + 1)
        for x in reversed(range(top)):
            mins[x] = min(x + digits(b, x), mins[x + 1])
        for q in (1, b - 1, b + 1, b**2 + 3):
            k = length(b, q - 1)
            for start in sorted({0, q // 2, q - 1}):
                lower = 0
                for u in range(start, top * b**k, q):
                    lower = mins[lower] + D * k + A - digits(b, u)
                    require(lower >= 0)
                    if lower >= top:
                        break
                require(lower >= top, b, p, q, start)
                stats["words"] += 1


if __name__ == "__main__":
    stats = Counter()
    for base in range(2, 13):
        guard_checks(base, stats)
        program(base, stats)
        increasing_words(base, stats)
    require(stats["wrong_split_rejected"] > 0)
    print(dict(stats))
