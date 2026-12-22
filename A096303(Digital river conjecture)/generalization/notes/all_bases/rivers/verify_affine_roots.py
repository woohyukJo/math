"""Finite affine-root, separation and digit-slot tests. Python 3.8+.

All arithmetic is integral. Each reported example checks the outgoing
quotients and both digit increments directly, even for negative arguments.
Run this file without arguments.
"""

from collections import defaultdict
from itertools import combinations
from math import gcd
from typing import NamedTuple


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def sign(a):
    return 1 if a > 0 else -1


def digits(b, x):
    require(x >= 0)
    result = 0
    while x:
        x, digit = divmod(x, b)
        result += digit
    return result


def split(b, a):
    """Return the b-prime part g and the coprime part u of |a|."""
    u = abs(a)
    require(b >= 2 and u > 0)
    while gcd(u, b) > 1:
        u //= gcd(u, b)
    return abs(a) // u, u


def clearing_depth(b, slope):
    """Smallest r with g | b**r, including partial factors of a composite b."""
    g, _ = split(b, slope)
    depth = 0
    while g > 1:
        g //= gcd(g, b)
        depth += 1
    return depth


class Root(NamedTuple):
    idx: int
    num: int
    den: int
    weight: int

    def residue(self, modulus):
        return self.num * pow(self.den, -1, modulus) % modulus


def roots(b, a, p, weights):
    """Solve the congruences for crossings in either direction."""
    result = []
    for i, slope in enumerate(a):
        g, u = split(b, slope)
        start = p[i] + min(slope, 0) + 1
        before = len(result)
        for offset in range(start, start + abs(slope)):
            if offset % g == 0:
                result.append(Root(i, -(offset // g), slope // g,
                                   sign(slope) * weights[i]))
        require(len(result) - before == u, b, slope, "root count")
    return result


def classes(nodes, modulus):
    groups = defaultdict(list)
    for node in nodes:
        q = node.residue(modulus)
        require((node.den * q - node.num) % modulus == 0, node, q)
        groups[q].append(node)
    return groups


def mass(nodes):
    return sum(node.weight for node in nodes)


def choose(groups):
    valid = [nodes for nodes in groups.values() if mass(nodes)]
    require(valid, "these examples require a nonzero root class")
    # Favor a larger class, so tied roots and later splits are exercised.
    return max(valid, key=lambda part: (len(part), abs(mass(part))))


def check_intersections(b, a, nodes, modulus):
    sets = [set() for _ in a]
    for root in nodes:
        sets[root.idx].add(root.residue(modulus))
    units = [split(b, slope)[1] for slope in a]
    for group, u in zip(sets, units):
        require(len(group) == u, b, "duplicate roots within one slope")
    maximum = 0
    for i, j in combinations(range(len(a)), 2):
        common = len(sets[i] & sets[j])
        require(common <= gcd(units[i], units[j]), b, i, j, common)
        maximum = max(maximum, common)
    return maximum


def increment(b, f, v, a, p):
    B = b**f
    require(0 <= v < v + 1 < B, b, f, v)
    result = []
    for slope, origin in zip(a, p):
        left, right = origin + slope * v, origin + slope * (v + 1)
        require(left // B == right // B, b, f, v, slope, origin, "slot exit")
        result.append(digits(b, right % B) - digits(b, left % B))
    return result


def check_case(b, a, p, weights, name, min_depth=0):
    require(len(set(a)) == len(a) == len(p) == len(weights) and all(a))
    nodes = roots(b, a, p, weights)
    t0 = min_depth
    while b**t0 <= 8 * max(map(abs, a))**2:
        t0 += 1
    maximum = check_intersections(b, a, nodes, b**t0)
    coarse = classes(nodes, b**t0)
    total = sum(w * sign(slope) * split(b, slope)[1]
                for slope, w in zip(a, weights))
    require(mass(nodes) == total == sum(map(mass, coarse.values())))
    M = max(clearing_depth(b, slope) for slope in a)
    require(all(b**M % split(b, slope)[0] == 0 for slope in a))
    group, t = choose(coarse), t0
    refinements = 0
    while True:
        s = t + M
        descendants = classes(group, b**(s + 2))
        if len(descendants) == 1:
            break
        sub = choose(descendants)
        require(0 < len(sub) < len(group))
        group, t = sub, s + 2
        refinements += 1

    require(refinements < len(a), b, name, "too many splits")
    z = next(iter(descendants))
    require(classes(nodes, b**t)[z % b**t] == group)
    require(mass(group) != 0)
    # Work at the two consecutive children just off this root.
    v = (z + b**s) % b**(s + 1)
    vp = (z + b**(s + 1)) % b**(s + 2)
    f = s + M + 4
    first = increment(b, f, v, a, p)
    second = increment(b, f, vp, a, p)
    members = {node.idx for node in group}
    expected = [-(b - 1) * sign(slope) if i in members else 0
                for i, slope in enumerate(a)]
    observed = [y - x for x, y in zip(first, second)]
    require(observed == expected, name, b, a, p, group, observed, expected)
    w1 = sum(x * w for x, w in zip(first, weights))
    w2 = sum(x * w for x, w in zip(second, weights))
    require(w2 - w1 == -(b - 1) * mass(group) != 0, b, name)
    witness = v if w1 else vp
    print(f"{name:12} b={b:2} roots={len(nodes):4} overlap={maximum:2} "
          f"total={total:6} class={mass(group):5} splits={refinements} "
          f"M={M:2} f={f:2} v={witness} increments=({w1},{w2})")
    return total, refinements, maximum


def progression(c, r, i, k):
    """Coefficients and weights use one-based indexing."""
    a = tuple(c + j * r for j in range(1, k + 1))
    weights = tuple(a[i - 1] * (j < k) - a[k - 1] * (j < i)
                    for j in range(1, k + 1))
    return a, weights


def main():
    cases = 0
    for b in (2, 3, 4, 6, 8, 10, 12, 15, 18, 21, 25, 35):
        # The total vanishes but the two roots -1 and 0 do not coincide.
        total, _, _ = check_case(b, (1, -b), (0, 0), (1, 1), "zero-total")
        require(total == 0)

        # The first two roots agree to the initial precision only.
        t0 = 0
        while b**t0 <= 8 * b**2:
            t0 += 1
        _, splits, _ = check_case(b, (1, -1, b), (-1, -b**(t0 + 1), b - 1),
                                  (2, -1, 1), "late-split")
        require(splits > 0)

        # Mixed signs and a large offset, with one nonunit covering
        # every prime of b and another possibly covering only some.
        check_case(b, (b, -b**2, 2 * b + 1, -2),
                   (-b**5 + 9, 7, -31, b**6 - 1),
                   (1, -3, 2, 4), "mixed")

        a, weights = progression(-69, 4, 7, 37)
        _, _, overlap = check_case(b, a, (0,) * len(a), weights, "linear")
        require(overlap > 0)
        cases += 4
    # In base six, 4 does not contain a factor of six, but the
    # b-prime part 4 needs two powers of six to clear it. The term
    # at the second slope must have unchanged increment after lifting.
    require(clearing_depth(6, 4) == 2)
    check_case(6, (1, 4), (-1, -12961), (1, 1), "partial", min_depth=4)
    print(f"All {cases + 1} finite affine-root checks passed.")


if __name__ == "__main__":
    main()
