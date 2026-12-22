"""Integer checks for affine digit slots, using Python 3.8+.

The unit construction uses only the nonzero nodes of each carry tree.
For nonunits the one-child test uses the reduced period of each individual
coefficient. The final examples show why the original period and the
weighted conclusion cannot both be used without a restriction on slopes.
"""

from math import gcd


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def digit_sum(b, x):
    require(b >= 2 and x >= 0, b, x)
    total = 0
    while x:
        x, digit = divmod(x, b)
        total += digit
    return total


def dot(weights, values):
    require(len(weights) == len(values))
    return sum(w * x for w, x in zip(weights, values))


def first_level(b, slopes):
    require(b >= 2 and slopes and all(slopes), b, slopes)
    r, B = 0, 1
    while B <= max(map(abs, slopes)) or any(
            gcd(a // gcd(a, B), b) != 1 for a in slopes):
        r += 1
        B *= b
    return r


def carry(B, a, p, v):
    """Python // and % use floor division, including for negative inputs."""
    return (p + a * (v + 1)) // B - (p + a * v) // B


def residues(B, a, p):
    """All nonzero carry inputs in a single reduced period."""
    g = gcd(a, B)
    M = B // g
    require(0 < abs(a) < B)
    inverse = pow(a // g, -1, M)
    # The step crosses a multiple of B from the left for a>0
    # and from the right for a<0, with different endpoint conventions.
    left, right = (B - a, B) if a > 0 else (0, -a)
    first = left + (p - left) % g
    nodes = {((t - p) // g * inverse) % M for t in range(first, right, g)}
    require(len(nodes) * g == abs(a), B, a, p, "carry count")
    sign = 1 if a > 0 else -1
    for v in nodes:
        require(carry(B, a, p, v) == sign, B, a, p, v)
    return nodes


def check_level(b, B, a, p):
    """Check one level and return the support over the original period B."""
    g = gcd(a, B)
    require(gcd(a, b * B) == g, "unstable gcd")
    M = B // g
    small = residues(B, a, p)
    larger = residues(b * B, a, p)
    # Exactly one lift v+t*M survives in the reduced period b*M.
    require({x % M for x in larger} == small and len(larger) == len(small),
            b, B, a, p, "reduced children")
    full = {v + j * M for v in small for j in range(g)}
    require(len(full) == abs(a))
    for v in full:
        children = sum(carry(b * B, a, p, v + j * B) != 0 for j in range(b))
        require(children in (0, gcd(a, b)), b, B, a, v, children)
        if g == 1:
            require(children == 1, b, B, a, v, "unit children")
    # For small examples compare the sparse construction with a full scan.
    if B <= 20000:
        direct = {v for v in range(B) if carry(B, a, p, v)}
        require(direct == full, b, B, a, p)
    return full


def increment(b, r, slopes, constants, weights, v):
    """Compute the weighted difference twice, from digits and from carries."""
    B = b**r
    require(0 <= v < v + 1 < B)
    direct = 0
    for a, p, w in zip(slopes, constants, weights):
        old, new = p + a * v, p + a * (v + 1)
        direct += w * (digit_sum(b, new % B) - digit_sum(b, old % B))
    carry_total = 0
    place = 1
    for _ in range(r):
        place *= b
        weight = sum(w * carry(place, a, p, v)
                     for a, p, w in zip(slopes, constants, weights))
        carry_total += (b if place == B else b - 1) * weight
    require(direct == dot(weights, slopes) - carry_total, b, r, v, "digit identity")
    return direct


def unit_example(b, slopes, constants, weights):
    require(len(set(slopes)) == len(slopes) == len(constants) == len(weights))
    require(all(gcd(a, b) == 1 for a in slopes) and dot(weights, slopes) != 0)
    r = first_level(b, slopes)
    B = b**r
    sets = [check_level(b, B, a, p) for a, p in zip(slopes, constants)]

    def vector(P, v):
        return tuple(carry(P, a, p, v) for a, p in zip(slopes, constants))

    # The sum over a period is the dot product, so some node is nonzero.
    nodes = sorted(set().union(*sets))
    charge = {v: dot(weights, vector(B, v)) for v in nodes}
    require(sum(charge.values()) == dot(weights, slopes))
    v = next(x for x in nodes if charge[x])
    root, period = v, B

    # Choose a child of nonzero weight. Whenever the support splits,
    # the selected child has fewer active coordinates. Two consecutive
    # levels without splitting supply two different inactive descendants.
    def split(P, x):
        current = vector(P, x)
        children = {x + t * P: vector(b * P, x + t * P) for t in range(b)}
        require(tuple(map(sum, zip(*children.values()))) == current, "conservation")
        active = [u for u, row in children.items() if any(row)]
        child = next(u for u in active if dot(weights, children[u]))
        return child, active

    for _ in range(2 * len(slopes)):
        child, active = split(B, v)
        if len(active) == 1:
            _, next_active = split(b * B, child)
            if len(next_active) == 1:
                first = next(v + t * B for t in range(b) if v + t * B != child)
                second = next(child + t * b * B for t in range(b)
                              if child + t * b * B != next_active[0])
                break
        v, B, r = child, b * B, r + 1
    else:
        raise AssertionError("no consecutive unsplit levels")

    f = r + 3  # One extra digit ensures v+1 also fits.
    for x in (first, second):
        require(x % period == root and not any(vector(b**f, x)), "slot exit", b, x)
    u = increment(b, f, slopes, constants, weights, first)
    w = increment(b, f, slopes, constants, weights, second)
    require(w - u == -(b - 1) * dot(weights, vector(B, v)) != 0, b, f, v, u, w)
    witness = first if u else second
    require(increment(b, f, slopes, constants, weights, witness) != 0)
    print(f"unit b={b:2} f={f:2} a={slopes} weights={weights} "
          f"descendants=({first},{second}) increments=({u},{w}) v={witness}")


def linear_weights(slopes, i, k):
    """Indices j,i,k start at one: lambda_j=a_i [j<k]-a_k [j<i]."""
    require(1 <= i < k <= len(slopes))
    return tuple(slopes[i - 1] * (j < k) - slopes[k - 1] * (j < i)
                 for j in range(1, len(slopes) + 1))


def nonunit_examples(b):
    # Signed nonunits can still have useful slots. Check the reduced
    # periods separately, without assuming a joint child conservation law.
    slopes = (b, -b**2, 2 * b + 1, -2)
    constants = (-(b**5) + 9, 7, -31, b**6 - 1)
    weights = (1, -3, 2, 4)
    require(dot(slopes, weights) != 0)
    f0 = first_level(b, slopes)
    supports = []
    for a, p in zip(slopes, constants):
        for r in range(f0, f0 + 2):
            full = check_level(b, b**r, a, p)
        supports.append(full)
    f = f0 + 1
    bad = set().union(*supports)
    sample = None
    for v in range(min(b**f - 1, 100)):
        if v in bad:
            continue
        value = increment(b, f, slopes, constants, weights, v)
        if value:
            sample = (v, value)
            break
    require(sample is not None, b, "no witness for the selected example")
    print(f"reduced b={b:2} f={f:2} slopes={slopes} "
          f"v={sample[0]} increment={sample[1]}")


def obstruction(b):
    # With slopes 1 and b, the weighted digit sum is just the top
    # digit of v. That digit is fixed on every allowed adjacent pair.
    slopes, constants, weights = (1, b), (0, 0), (1, -1)
    f, B = 3, b**3
    require(dot(weights, slopes) == 1 - b != 0)
    parents = check_level(b, b**2, b, 0)
    counts = {sum(carry(B, b, 0, v + j * b**2) != 0 for j in range(b))
              for v in parents}
    require(counts == {0, b}, b, "nonunit branching")
    allowed = 0
    for v in range(B - 1):
        if any(carry(B, a, 0, v) for a in slopes):
            continue
        allowed += 1
        require(v // (B // b) == (v + 1) // (B // b))
        require(increment(b, f, slopes, constants, weights, v) == 0, b, v)
    require(allowed == B - b)
    print(f"obstruction b={b:2} f={f} original child counts=(0,{b}), "
          f"all {allowed} allowed pairs have zero increment")


if __name__ == "__main__":
    for base in (2, 3, 4, 6, 7, 8, 10, 12, 15, 18, 21, 25, 35):
        a = tuple(1 - 3 * base + j * base for j in range(1, 7))
        p = (-13, base**4, -base**7, 0, 12345, -987654321)
        unit_example(base, a, p, linear_weights(a, 2, 5))
        unit_example(base, (1, -1, base + 1), (0, -2, base**3), (1, -2, 3))
        nonunit_examples(base)
        obstruction(base)
    print("All affine slot checks passed.")
