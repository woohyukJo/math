"""Check the prefix bound, the clock circle and digit grids on finite data.

Only exact identities used in the hand arguments are tested here.
"""

from collections import Counter, defaultdict
from math import gcd


def require(ok, *details):
    if not ok:
        raise AssertionError(details)


def s(b, x):
    total = 0
    while x:
        x, r = divmod(x, b)
        total += r
    return total


def prefix_check():
    # Stop before evaluating the giant exponents. Check the *last*
    # inputs of all prefix blocks, which maximize the jump destination.
    count = 0
    for b in range(2, 19):
        D = b - 1
        M = 0
        for t in range(16):
            require(s(b, M) == t, b, t, M)
            for e in (0, 3):
                d = t + e + 1
                k, Q = 1, b
                while Q < d + k * D:
                    k, Q = k + 1, Q * b
                J = d + D * k
                U = b * M + 1
                for v in range(U):
                    x = v * Q + Q - 1
                    require(x + s(b, x) + e < U * Q + J, b, t, v)
                    count += 1
            exponent = (M + t + 2) // D
            if exponent > 20 or M + b**exponent > 10000:
                break
            M += b**exponent
    return count


def circle_check():
    total = 0
    for b in range(2, 19):
        m = b - 1
        m //= m & -m
        for d in (2*m+1, 5*m+3, 73):
            seen = set()
            for r in range(m):
                if r in seen:
                    continue
                idx, y = {}, r
                while y not in idx:
                    idx[y] = len(idx)
                    seen.add(y)
                    y = (2*y) % m
                length = len(idx)
                period = length * d
                points = []
                for x in range(d):
                    if (x + d) % m not in idx:
                        continue
                    start = x - idx[(x+d) % m] * d
                    points.append(start % period)
                    value, acc = x, 0
                    for _ in range(37):
                        acc += s(b, value)
                        value += s(b, value) + d
                        projected = value - idx[(value+d) % m] * d
                        require((projected - start - acc) % period == 0, b, d, x)
                        total += 1
                points.sort()
                wrapped = points[1:] + [points[0] + period]
                require(max(y-x for x,y in zip(points, wrapped)) <= 2*m, b, d, r)
    return total


def grid_check():
    # Condition a progression on a lower digit string. Compare all
    # resulting residue multiplicities with the predicted coset.
    count = 0
    for b in range(2, 19):
        for a in (1, b, b+2, b*b-1, 2**10, 3**8, 5**7):
            for k in range(1, 4):
                P = b**k
                for i in range(k):
                    low = b**i
                    stride = gcd(a, P) * low // gcd(a, low)
                    groups = defaultdict(Counter)
                    for u in range(P):
                        value = (a*u + b + 3) % P
                        groups[value % low][value] += 1
                    for dist in groups.values():
                        require(len(dist) == P // stride, b, a, k, i)
                        require(len(set(dist.values())) == 1, b, a, k, i)
                        require(len({v % stride for v in dist}) == 1, b, a, k, i)
                        count += 1
    return count


if __name__ == "__main__":
    print("Prefix endpoints:", prefix_check())
    print("Circle identities:", circle_check())
    print("Conditional grids:", grid_check())
