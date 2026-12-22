"""Exact finite computations of the rational digit space.

Run with Python 3.9+ and no dependencies. Basis reduction uses Fraction.
All vectors in the two-scale tests, including both arguments of w,
are integer vectors. A finite sample is not a general rank theorem.
"""

from fractions import Fraction
from itertools import combinations
from math import gcd, lcm


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def w(b, z):
    """Signed factor of z supported on primes coprime to b."""
    if z == 0:
        return 0
    while gcd(z, b) > 1:
        z //= gcd(z, b)
    return z


def primitive(values):
    """Clear denominators, remove common content, normalize the sign."""
    scale = lcm(*(x.denominator for x in values))
    vec = [x.numerator * (scale // x.denominator) for x in values]
    common = gcd(*vec)
    if common == 0:
        return tuple(vec)
    if next(x for x in vec if x) < 0:
        common = -common
    return tuple(x // common for x in vec)


def insert(basis, candidate):
    """Append a pivot column if it increases rational rank."""
    column = list(map(Fraction, candidate))
    for pivot in sorted(basis):
        if column[pivot]:
            coeff = column[pivot] / basis[pivot][pivot]
            column = [x - coeff * y for x, y in zip(column, basis[pivot])]
    if not any(column):
        return False
    pivot = next(i for i, x in enumerate(column) if x)
    basis[pivot] = primitive(column)
    return True


def coordinate_classes(columns, n):
    rows = [tuple(col[i] for col in columns) for i in range(n)]
    groups = {}
    for i, row in enumerate(rows):
        if any(row):
            groups.setdefault(primitive(row), []).append(i)
    return rows, list(groups.values())


def isolate(columns, rows, group):
    """Take v nonzero on the class and y zero precisely on that class
    among the nonzero rows. A finite moment curve avoids the other kernels.
    """
    form = rows[group[0]]
    pivot = next(i for i, x in enumerate(form) if x)
    v = columns[pivot]
    require(all(v[i] for i in group))
    kernel = [tuple(form[pivot] * x - form[j] * u for x, u in zip(col, v))
              for j, col in enumerate(columns) if j != pivot]
    other = [i for i, row in enumerate(rows) if any(row) and i not in group]
    # Each unwanted zero is a root of a nonzero polynomial of degree
    # at most len(kernel)-1. In rank one there are no other classes.
    trials = 1 + len(other) * max(0, len(kernel) - 1)
    for t in range(1, trials + 1):
        y = tuple(sum(col[i] * t**j for j, col in enumerate(kernel))
                  for i in range(len(rows)))
        if all(y[i] for i in other):
            require(all(y[i] == 0 for i in group))
            return v, primitive(y)
    raise AssertionError(("failed to isolate class", group))


def two_scales(b, y, v, group):
    # For y_i != 0, b**K is a multiple of b times the b-prime part
    # of y_i, so adding either scaled vector preserves that part.
    factor = lcm(*(z // w(b, z) for z in y if z))
    K, power = 1, b
    while power % (b * factor):
        power *= b
        K += 1
    require(power == b**K)
    masked = tuple(w(b, x) if i in group else 0 for i, x in enumerate(v))
    require(any(masked))
    for i, (z, x) in enumerate(zip(y, v)):
        at_k = w(b, z + power * x)
        at_next = w(b, z + b * power * x)
        start = w(b, z)
        require(b * (at_k - start) - (at_next - start) == (b - 1) * masked[i],
                "two-scale identity", b, K, i, group)
    return masked, K


def digit_space(b, slopes, matrix):
    """Iterate V -> V + span{B w_G(v)} until the dimension stabilizes."""
    n = len(slopes)
    require(b >= 2 and n and len(matrix) == n)
    require(all(len(row) == n and not any(row[i:]) for i, row in enumerate(matrix)))
    basis = {}
    insert(basis, slopes)
    dimensions, zero_rows = [], []
    checks = max_k = 0
    while True:
        columns = [basis[k] for k in sorted(basis)]
        rows, groups = coordinate_classes(columns, n)
        dimensions.append(len(columns))
        zero_rows.append({i for i, row in enumerate(rows) if not any(row)})
        new = []
        for group in groups:
            v, y = isolate(columns, rows, group)
            masked, K = two_scales(b, y, v, group)
            checks += 1
            max_k = max(K, max_k)
            new.append(tuple(sum(row[j] * masked[j] for j in group) for row in matrix))
        for col in new:
            insert(basis, col)
        if len(basis) == len(columns):
            return rows, dimensions, zero_rows, checks, max_k


def river_system(depth, length):
    """Row order is d, auxiliary entries ending at x, Y_0,...,Y_(length-1).

    depth=None gives x=A-d+s(d). A numerical depth starts with A-d
    and performs exactly that many substitutions x'=A-d-s(x).
    """
    slopes, matrix = [], []

    def add(a, terms):
        i = len(slopes)
        slopes.append(a)
        matrix.append(dict(terms))
        return i

    add(1, {})
    if depth is None:
        x = add(-1, {0: 1})
    else:
        x = add(-1, {})
        for _ in range(depth):
            x = add(-1, {x: -1})
    orbit = []
    prev = x
    for _ in range(length):
        row = matrix[prev].copy()
        row[prev] = 1
        prev = add(slopes[prev] + 1, row)
        orbit.append(prev)
    B = [[row.get(j, 0) for j in range(len(slopes))] for row in matrix]
    return slopes, B, x, orbit


def digit_sum(b, x):
    require(x >= 0)
    result = 0
    while x:
        x, digit = divmod(x, b)
        result += digit
    return result


def check_recurrence(b, depth, slopes, B, x, orbit):
    """Compare actual nonnegative river steps with the triangular form."""
    A = b**14 + 97
    for d in (1, b + 2, b**7 - 1, A // 3):
        values = [d, A - d]
        if depth is None:
            values[-1] += digit_sum(b, d)
        else:
            for _ in range(depth):
                values.append(A - d - digit_sum(b, values[-1]))
        require(len(values) - 1 == x)
        for _ in orbit:
            values.append(values[-1] + digit_sum(b, values[-1]) + d)
        sums = [digit_sum(b, z) for z in values]
        for i, value in enumerate(values):
            constant = 0 if i == 0 else A
            predicted = constant + slopes[i] * d + sum(B[i][j] * sums[j] for j in range(i))
            require(value == predicted, b, depth, d, i, "triangular recurrence")


def example(b, depth, length):
    slopes, B, x, orbit = river_system(depth, length)
    check_recurrence(b, depth, slopes, B, x, orbit)
    rows, dims, zeros, checks, max_k = digit_space(b, slopes, B)
    require(orbit[0] in zeros[0], "initial Y_0 slope")
    # Rank of the projection to the input and all the displayed iterates.
    projected = {}
    for i in [x] + orbit:
        require(insert(projected, rows[i]), b, depth, i, "dependent orbit form")
    require(len(projected) == length + 1, "joint rank")
    require(all(any(rows[i]) for i in orbit), b, depth, "zero orbit form")
    for i, j in combinations(orbit, 2):
        require(primitive(rows[i]) != primitive(rows[j]), b, depth, i, j, "proportional")
    first = next(step for step, old in enumerate(zeros) if orbit[0] not in old)
    name = "plus" if depth is None else f"nested-{depth}"
    print(f"b={b:2} {name:10} orbit={length:2} dim={'/'.join(map(str, dims))} "
          f"Y0_active={first} checks={checks} max_K={max_k}")
    return checks


if __name__ == "__main__":
    count = 0
    for radix in (2, 3, 4, 6, 7, 10, 12, 15, 18, 25, 30):
        for nesting in (None, 1, 3, 8):
            count += example(radix, nesting, 8)
    count += example(12, 16, 12)
    print(f"All 45 finite systems passed with {count} two-scale identities.")
