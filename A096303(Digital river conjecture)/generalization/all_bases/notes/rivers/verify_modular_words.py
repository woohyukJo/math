"""Finite checks for ModularWords, using integer arithmetic only.

Tests the prefix residue construction and the one-step identity.
The word census checks a finite sample and is not used for any limit.
"""

from collections import Counter
from itertools import product
from math import gcd


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def s(b, x):
    require(x >= 0)
    result = 0
    while x:
        x, digit = divmod(x, b)
        result += digit
    return result


def prefix_test(b, Q, stats):
    D = b-1
    S = 2*Q + D
    V = 1
    for j in range(Q-1):
        V += b**(2*j+1)
    remaining, pos = S-Q, 2*Q
    while remaining:
        V += min(D, remaining)*b**pos
        remaining -= min(D, remaining)
        pos += 1
    vals = {V % Q: V}
    for j in range(Q-1):
        u = D*b**(2*j+1)
        before = len(vals)
        vals.update({(x+u) % Q: x+u for x in vals.values()})
        require(before == Q or len(vals) > before)
    require(len(vals) == Q)
    for residue, x in vals.items():
        require(s(b, x) == S and x % b and x % Q == residue)
        require(x < b**(S//D + 2*Q + 2))
        stats["prefixes"] += 1


def first_step_test(b, N, stats):
    D = b-1
    for entry in (0, 2, 7*b+1):
        origin = b**12+123
        d = 2*D*N+13
        valid = {(origin+entry+s(b, entry)+d+1-D*t) % N for t in range(1, N+1)}
        require(len(valid) == N)
        stats["progressions"] += 1


def collisions(b, stats):
    D = b-1
    for g in range(D, D*101, D):
        R, rem = divmod(g+1+s(b, g-1), D)
        require(rem == 0 and b**R > g)
        for a in (0, 1, b+2):
            x = (a*b+1)*b**R-1
            require(s(b, x) == g+s(b, x+g))
            stats["collisions"] += 1


def census(b, N, n, q, e, start, stats):
    D = b-1
    alpha = (D & -D).bit_length()-1
    g = gcd(D, N)
    phases = set()
    j, z = alpha, (2**alpha*(start+e)-e) % D
    while (j % q, z) not in phases:
        phases.add((j % q, z))
        j, z = j+1, (2*z+e) % D
    allowed = set()
    for r, phase in phases:
        slots = []
        for _ in range(n):
            slots.append(range(phase % g, N, g))
            phase = (2*phase+e) % D
        for word in product(*slots):
            allowed.add((r, word))
    values = []
    x = start
    for i in range(30000):
        values.append(x % N)
        x += s(b, x)+e
    seen = {(i % q, tuple(values[i:i+n])) for i in range(alpha, len(values)-n+1)}
    require(seen <= allowed)
    stats["observed"] += len(seen)
    stats["allowed"] += len(allowed)
    stats["missing_in_sample"] += len(allowed - seen)


if __name__ == "__main__":
    row = Counter()
    for b in range(2, 24):
        for N in range(1, 80):
            if gcd(N, b-1) == 1:
                first_step_test(b, N, row)
                if gcd(N, b) == 1:
                    prefix_test(b, N, row)
        collisions(b, row)
        for N in (b, b+1, 2*(b-1), 7):
            census(b, N, 2, 3, 0, 1, row)
            census(b, N, 2, 2, 5, 0, row)
    print(dict(row))
