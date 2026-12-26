"""Exact arithmetic examples for HighCarryMeetings and ActiveEdges.

Tower powers are encoded as sparse signed sums of powers of the radix.
The checks are finite and do not establish the positive density result.
"""

from collections import Counter
from itertools import product


def check(test, *args):
    if not test:
        raise AssertionError(args)


def digits(b, x):
    check(x >= 0)
    result = 0
    while x:
        x, r = divmod(x, b)
        result += r
    return result


def sparse_digits(b, terms):
    """Digit sum of sum(c * b**i), in passing from low exponents to high."""
    position = carry = total = 0
    for i, c in sorted(terms.items()):
        check(i >= position)
        while position < i and carry not in (-1, 0):
            carry, r = divmod(carry, b)
            total += r
            position += 1
        if carry == -1:
            total += (b - 1) * (i - position)
        position = i
        carry += c
    check(carry >= 0)
    return total + digits(b, carry)


def same_sparse(b, x, y):
    terms = x.copy()
    for i, c in y.items():
        terms[i] = terms.get(i, 0) - c
    check(sparse_digits(b, terms) == 0)


def parameters(b, N, L, W):
    D = b - 1
    R0 = 8 * (N + 1)**2 * (D * (L + 1) + W)
    p0 = (R0 * (2 * N + 1) + D * (2 * N - 1) // 2) // (D * (2 * N - 1))
    c0 = (N + 4) * (R0 + D * L + W) // D
    return R0, p0, c0


def high_inputs(b, N, L, h, j, a, q, Q, horizon, stats):
    D, W = b - 1, b
    R0, p0, c0 = parameters(b, N, L, W)
    R = R0 + j
    p, k = Q + p0, N * Q + c0 + h
    # Physical prefix V=1, so e=d-1.  Work with x itself, not just its offset.
    x = {k: 1, 0: a}
    if a < 0:
        A = D * (c0 + h) - R - 1 + a - digits(b, -a - 1)
    else:
        z = R - a - digits(b, a) - 1
    for i in range(1, horizon + 1):
        sx = sparse_digits(b, x)
        hi = (sx + Q // 2) // Q
        x[p] = x.get(p, 0) + 1
        x[q] = x.get(q, 0) + hi - D
        x[0] += sx - hi * Q - R - 1
        if i <= N:
            if a < 0:
                check(A > 0)
                expected = {k: 1, p: i, q: (N - i) * D, 0: A}
                A += digits(b, A) - R + digits(b, i) + digits(b, (N - i) * D)
            else:
                check(z > 0)
                expected = {k: 1, p: i, q: -D, 0: -1 - z}
                z += digits(b, z) + R + D - D * p0 - digits(b, i - 1)
        elif i == N + 1:
            u = A if a < 0 else -1 - z
            check(0 < u < Q)
            expected = {k: 1, p: i, q: -D, 0: u}
            Z = D * q + R + D - 2 - D * p0 - digits(b, N) - u - digits(b, u)
        else:
            check(0 <= Z < Q)
            expected = {k: 1, p: i, q: -D, 0: -1 - Z}
            Z += digits(b, Z) + R + D - D * p0 - digits(b, i - 1)
        same_sparse(b, x, expected)
        stats["sparse clocks"] += 1


def lattice_check(b, S, N, h, j, ell, v, q, Q, stats, M=1):
    """Use one exponent p and drift for all N. Fold the separated neighborhoods."""
    D = b - 1
    R0, p0, _ = parameters(b, S, 3, b)
    p, R = Q + p0, R0 + j
    k = N * p + h
    x = {k: 1, q: ell * D * M, 0: ell * D * p0 + v}
    lower = ell < 0 or (ell == 0 and v < 0)
    l = N + ell if lower else ell
    if lower:
        cost = digits(b, -ell * D * M) + digits(b, -ell * D * p0 - v - 1)
        a = D * h - 1 + v - cost + l * D * p0 - R
    else:
        cost = digits(b, ell * D * M) + digits(b, ell * D * p0 + v)
        a = v + cost + l * D * p0 - R
    for i in range(1, S + 4):
        sx = sparse_digits(b, x)
        hi = (sx + Q // 2) // Q
        x[p] = x.get(p, 0) + 1
        x[q] = x.get(q, 0) + M * (hi - D)
        x[0] += sx - hi * Q - R - 1
        if i <= l:
            check(0 < a < Q)
            expected = {k: 1, p: i, q: (l - i) * D * M, 0: a}
            a += digits(b, i) + digits(b, a) + digits(b, (l - i) * D * M) - R
        elif i <= S:
            check(a < 0)
            expected = {k: 1, p: i, q: -D * M, 0: a}
            a += digits(b, i - 1) - digits(b, -1 - a) + D * p0 - digits(b, D*M) - R
        elif i == S + 1:
            check(0 < a < Q)
            expected = {k: 1, p: i, q: -D * M, 0: a}
            z = D * q + R + digits(b, D*M - 1) - 1 - D * p0 - digits(b, S) - a - digits(b, a)
        else:
            check(0 <= z < Q)
            expected = {k: 1, p: i, q: -D * M, 0: -1 - z}
            z += digits(b, z) + R + digits(b, D*M) - D * p0 - digits(b, i - 1)
        same_sparse(b, x, expected)
        stats["lattice clocks" if M == 1 else "sparse multiplier clocks"] += 1


def signed_folds(b, n, stats):
    D = b - 1
    if n <= 2:
        u = b * b - n * D
    else:
        u = b**(2 * ((n + 1) // 2) - 1) - 1 - (n // 2) * D
    images = [x + digits(b, x) for x in range(u, u + (n + 1) * D, D)]
    check(max(images) - min(images) <= (n - 1) * D)
    children = set()
    for v, w in zip(images, images[1:]):
        children.update(range(min(v, w), max(v, w), D))
        stats["negative input edges"] += (v > w)
    check(len(children) < n)
    stats["signed folds"] += 1


def physical_menus(b, stats):
    D = b - 1
    for i, tau, u in product(range(2), range(1, 4), range(1, b)):
        k = 3 + tau
        d = 40 + i * D + 1 - tau * D
        V = 1 + b
        e = d - digits(b, V)
        check(e >= 0)
        Y = V * b**k
        x = Y - u
        v = x + digits(b, x) + e - Y
        w = x + D + digits(b, x + D) + e - Y
        check(v == d + k * D - 2 * u)
        check(w == d + 2 * D - 2 * u)
        check(len(range(w, v, D)) == k - 2)
        stats["junctions"] += 1


if __name__ == "__main__":
    totals = Counter()
    for b in range(3, 13):
        physical_menus(b, totals)
        for n in range(1, 101):
            signed_folds(b, n, totals)
        for c, d in product(range(-5, 6), range(1, 6)):
            x = c + b**4 * (d - 1) + b**10
            check(digits(b, x) == sparse_digits(b, {0: c, 4: d - 1, 10: 1}))
    for b, N in product((3, 4, 5, 7, 11), (2, 3, 5)):
        D, L = b - 1, 3
        R0, p0, c0 = parameters(b, N, L, b)
        q = 4 * c0 + 200
        Q = b**q
        for h, j in ((0, 0), (1, 0), (1, D), (3, 3 * D - 2)):
            for a in range(-b, b + 1):
                high_inputs(b, N, L, h, j, a, q, Q, N + 9, totals)
    for b, S in product((3, 4, 7, 11), (3, 5)):
        R0, p0, c0 = parameters(b, S, 3, b)
        q = 4 * c0 + 200
        Q = b**q
        for N in range(2, S + 1):
            for ell, v in product(range(-N, S + 1), (-b, 0, b)):
                for h, j in ((0, 0), (3, 0), (2, 2 * b - 3)):
                    lattice_check(b, S, N, h, j, ell, v, q, Q, totals)
                M = b**7 + b**2 + 1
                lattice_check(b, S, N, 0, 0, ell, v, q, M*Q, totals, M)
    print(dict(totals))
