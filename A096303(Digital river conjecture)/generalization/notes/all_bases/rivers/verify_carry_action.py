"""Finite integer checks of the triangular carry action. Run with Python 3."""

from collections import Counter
from functools import lru_cache
from random import Random


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


@lru_cache(maxsize=32768)
def digit_sum(b, x):
    require(b >= 2 and x >= 0, b, x)
    result = 0
    while x:
        x, digit = divmod(x, b)
        result += digit
    return result


def action(b, a, Z):
    """Compute S_a(Z) using the accumulated digit changes on earlier rows."""
    require(len(a) == len(Z))
    out = []
    delta = 0
    for shift, z in zip(a, Z):
        t = shift + delta
        require(z >= 0 and z + t >= 0, "outside the nonnegative domain", b, z, t)
        out.append(z + t)
        delta += digit_sum(b, z + t) - digit_sum(b, z)
    return tuple(out)


def check_laws(b, a, c, Z, m, counts):
    require(m > 0 and len(a) == len(c) == len(Z))
    both = action(b, tuple(x + y for x, y in zip(a, c)), Z)
    require(action(b, a, action(b, c, Z)) == both, b, "composition")
    require(action(b, c, action(b, a, Z)) == both, b, "reverse order")
    counts["compositions"] += 2
    value = Z
    for _ in range(m):
        value = action(b, a, value)
    require(value == action(b, tuple(m * x for x in a), Z), b, "power", m)
    counts["powers"] += 1


def check_switch(b, a, Z, counts):
    """Modify only digit L of the first row with nonzero shift."""
    i = next(j for j, x in enumerate(a) if x)
    sign = 1 if a[i] > 0 else -1
    D = b - 1
    place = b
    while place <= abs(a[i]):
        place *= b
    # place = b**L. Keep every digit outside L-1, L, L+1.
    unit = place // b
    span = place * b**2
    old = Z[i]
    lower = old % unit
    upper = old // span * span
    pattern = D * unit if sign > 0 else D * (place + b * place)
    z = upper + pattern + lower
    zp = z + sign * D * place
    require(unit <= abs(a[i]) < place)
    require(z // span == zp // span and z % place == zp % place)
    require((z // unit) % b**3 == (D if sign > 0 else D * (b + b**2)))
    require((zp // unit) % b**3 == (D * (1 + b) if sign > 0 else D * b**2))

    before = digit_sum(b, z + a[i]) - digit_sum(b, z)
    after = digit_sum(b, zp + a[i]) - digit_sum(b, zp)
    require(after - before == -sign * D, b, i, "digit increment")
    counts["positive switches" if sign > 0 else "negative switches"] += 1

    original = Z[:i] + (z,) + Z[i + 1:]
    modified = Z[:i] + (zp,) + Z[i + 1:]
    correction = tuple(0 if j <= i else -sign * D for j in range(len(Z)))
    predicted = action(b, correction, action(b, a, original))
    observed = action(b, a, modified)
    require(predicted[:i] == observed[:i] == original[:i])
    require(predicted[i] % place == observed[i] % place)
    require(observed[i] - predicted[i] == sign * D * place)
    require(predicted[i + 1:] == observed[i + 1:], b, i, "propagated correction")
    counts["suffix equalities"] += len(Z) - 1 - i
    counts["initial coordinate" if i == 0 else "later coordinate"] += 1


def orbit(b, x, d, length):
    require(x >= 0 and d >= 0 and x + d > 0)
    values = [x]
    for _ in range(length - 1):
        x = x + digit_sum(b, x) + d
        values.append(x)
    return tuple(values)


def check_rivers(b, counts):
    large = b**100 + 41
    for h, r in ((0, 0), (0, 5), (0, -7), (19, 0), (-12, 0), (21, -3),
                 (-30, 5), (large, -b), (-large, b), (-large, -large)):
        x, d = large + 97, abs(r) + 13
        original = orbit(b, x, d, 35)
        shifted = orbit(b, x + h, d + r, 35)
        a = tuple(h + i * r for i in range(len(original)))
        require(action(b, a, original) == shifted, b, h, r, "river")
        counts["orbit pairs"] += 1
        counts["orbit coordinates"] += len(original)


def main():
    rng = Random(123456789)
    counts = Counter()
    for b in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 25, 30, 49):
        counts["bases"] += 1
        for L in (1, 2, 7, 40, 128, 513):
            size = b**L
            edge = size // b
            for magnitude in sorted({edge, (edge + size) // 2, size - 1}):
                for sign in (1, -1):
                    for i in (0, 2, 7):
                        a = tuple(0 if j < i else sign * magnitude if j == i
                                  else 0 if j % 3 == 0 else rng.randint(-size, size)
                                  for j in range(10))
                        c = tuple(rng.randint(-size, size) for _ in a)
                        Z = tuple(rng.randrange(10000 * size, 20000 * size) for _ in a)
                        check_laws(b, a, c, Z, rng.choice((1, 2, 3, 5, 11)), counts)
                        check_switch(b, a, Z, counts)
        check_rivers(b, counts)
    for key, count in counts.items():
        print(key, count)


if __name__ == "__main__":
    main()
