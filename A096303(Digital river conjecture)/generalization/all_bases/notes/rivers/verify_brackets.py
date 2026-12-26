"""Finite arithmetic examples for Brackets and TwoDriftSeparation.

Check the interval updates, the low-digit choices giving a stop, the
coarse and fine clock adjustments, and some explicit comparison bounds.
Uses only integer operations and no external packages.
"""

from collections import Counter
from math import isqrt


def check(value, *why):
    if not value:
        raise AssertionError(why)


def s(b, n):
    check(n >= 0, b, n)
    z = 0
    while n:
        n, d = divmod(n, b)
        z += d
    return z


def ceildiv(x, y):
    return (x + y - 1) // y


def test_brackets(b, stats):
    D = b - 1
    m = D // (D & -D)
    alpha = (D // m).bit_length()-1

    def F(x):
        return x + s(b, x)

    for j in range(alpha+1):
        g = m * 2**j
        for p in range(2*g, (b+1)*D+1, g):
            if max(F(v) for v in range(g, p, g)) > p:
                continue
            orders = {v: ceildiv(v+1+s(b, v-1), D) for v in range(g, p, g)}
            B = b**(max(orders.values())+3)
            check(B > p)

            def transition(y, u):
                for z in (y-u, y+p-u):
                    if z//B != y//B:
                        continue
                    offset = F(z % B)-F(y % B)
                    check(offset == F(z)-F(y) and offset % g == 0)
                    if abs(offset) > p:
                        continue
                    if offset == 0 or abs(offset) == p:
                        check({F(z), F(z)+p} & {F(y), F(y)+p})
                        return None
                    origin = min(F(y), F(z))
                    new_y = F(y) + max(offset, 0)
                    check(origin < new_y < origin+p and new_y-origin == abs(offset))
                    return abs(offset)
                raise AssertionError((b, y, u, p, B))

            for u0 in orders:
                for r in range(25):
                    for y in (B+r, 2*B-1-r, B+r*(B//25)):
                        transition(y, u0)
                        stats["transitions"] += 1
                u = u0
                for _ in range(max(1, alpha)):
                    y = 2*B + (g if p < D else b**orders[u]-1+u)
                    u = transition(y, u)
                    if u is None:
                        break
                check(u is None, b, g, p, u0)
                stats["stopping_words"] += 1
            stats["parameter_pairs"] += 1


def check_margins(b, stats):
    D = b-1
    M = 0
    for j in range(1, D+1):
        k = (M+j+1)//D
        if k >= 27:
            break
        M += b**k
    check(k >= 27)
    for k in range(4, 81):
        K = D*k
        check(3*b*K+10*b < b**k)
    check(4*D*6 <= b**3)
    check(ceildiv(6*b+1, D-1) <= 2*b-1)
    stats["margin_bases"] += 1


def test_spacings(b, stats):
    # r divisible by 40 makes all the fractional powers integers.
    r = 40
    P = b**r
    X = b**(19*r//20)
    K = b**(r//8)
    Q = b**(3*r//2)
    for period in sorted({1, 2, b-1}):
        for p in [b**30, 3*b**30+1, P//1000, P//64]:
            check(b**30 <= p <= P//64)
            A = p*ceildiv(P, p) + ceildiv(p, period*K)
            gap = period * ceildiv(p, period*K)
            check(P <= A < 2*P and K*gap >= p)
            for x in (0, 1, A//2, A+2*(b-1)*r):
                for residue in range(period):
                    Z = Q+X//2-x
                    low = ceildiv(3*Z, 3*A+2*p)
                    high = (3*Z)//(3*A+p)
                    first = low + (residue-low) % period
                    check(first + K*period <= high)
                    move = (Z-first*A) % p // gap
                    n = first + period*move
                    k = (Z-n*A)//p
                    check(0 <= move <= K and n % period == residue and 0 <= k < n)
                    off = x + n*A + k*p - Q
                    check(0 <= Z-n*A-k*p <= gap)
                    check(0 <= off and off + n*(3*r//2)*(b-1) <= X)
                    stats["spacing_choices"] += 1


if __name__ == "__main__":
    counts = Counter()
    for base in range(2, 26):
        test_brackets(base, counts)
    for base in range(11, 151):
        check_margins(base, counts)
    for base in (11, 12, 16, 18, 23, 35, 101):
        test_spacings(base, counts)
    print(dict(counts))
