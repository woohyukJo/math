"""Exact checks for DoubleFold.md and the counting argument of CausalEdges.md."""
from functools import lru_cache
from random import Random


@lru_cache(maxsize=None)
def power(b, r):
    return b ** r


def weight(x, b):
    assert x >= 0
    if b & (b - 1) == 0:
        if b == 2:
            return x.bit_count()
        bits = b.bit_length() - 1
        mask = ((1 << (((x.bit_length() + bits - 1) // bits) * bits)) - 1) // (b - 1)
        return sum(((x >> j) & mask).bit_count() << j for j in range(bits))
    if x.bit_length() < 90:
        result = 0
        while x:
            x, u = divmod(x, b)
            result += u
        return result
    n = x.bit_length() // (2 * b.bit_length())
    u, v = divmod(x, power(b, n))
    return weight(u, b) + weight(v, b)


def step(b, x, d):
    return x + weight(x, b) + d


def solve(b, p, k, U, a, low, residue):
    D = b - 1
    B = U * power(b, k)
    x, y = B - a, B + D - a
    assert 1 <= a <= D and U % b
    c = weight(U, b) + 2 * D - 2 * a
    g = D * (k - 2)
    assert step(b, x, 0) == B + c + g and step(b, y, 0) == B + c
    t = 19 * k // 20
    l = t - 2
    block = power(b, l)
    W = (low + B) // block + 2
    assert low + B <= (W - 1) * block < (W + 1) * block < low + B + power(b, t)
    high = weight(W, b)
    # lambda * Dk, computed with integer arithmetic.
    a1 = (4 * (high - c + D * k) + D * (2 * l - k)) // 10
    a2 = (D * k - a1) // 2
    a2 -= (a2 - (2 * a1 - weight(U, b) - residue)) % D
    assert 0 < a1 < g
    C = c + a1
    r = (k - 2) // 2
    while True:
        g2 = g - D * r + 1 + weight(a1 - 1, b) + weight(g - a1, b)
        assert 0 < a2 < g2
        g3 = g2 - D * r + 1 + weight(a2 - 1, b) + weight(g2 - a2, b)
        if g3 <= 0:
            break
        r += 1
    assert g3 in (0, -D, -2 * D)
    target = 2 * a1 - D * r + 1 + weight(a1 - 1, b) + c - a2 - high
    if g3:
        R = 1 + (-g3) // D
        modulus = power(b, R + 1)
    else:
        modulus = 1
    slots = modulus - 1
    h = (b + 1) // 2
    rest = target - 1 - h * slots
    assert 0 <= rest <= D * (l - r - 2 - 2 * slots)
    filled, rem = divmod(rest, D)
    padding = power(b, filled) * (1 + rem) - 1

    def pack(n):
        assert 0 <= n <= slots
        rep = (power(b, 2 * slots) - 1) // (b * b - 1)
        switches = (power(b, 2 * n) - 1) // (b * b - 1)
        return 1 + b * (h * rep + D * switches) + padding * power(b, 2 * slots + 1)

    V0 = W * power(b, l - r) + pack(0)
    s2 = weight(2 * V0 - B // power(b, r), b)
    z = -a2 + D * r - 1 - weight(a2 - 1, b) - C + s2 + g3
    n = 0 if g3 == 0 else (power(b, R) - 1 - z) * pow(D, -1, modulus) % modulus
    V = W * power(b, l - r) + pack(n)
    d = V * power(b, r) - B - C
    assert low <= d < low + power(b, t) and (d - residue) % D == 0
    assert weight(V, b) == high + target
    assert weight(2 * V - B // power(b, r), b) == s2 + D * n

    # Do all four iterations on the original integers, independently of
    # the signed formulas used to construct d.
    X, Y = y, x
    points = []
    for _ in range(4):
        X, Y = step(b, X, d), step(b, Y, d)
        points.append((X, Y))
    assert points[0] == (V * power(b, r) - a1, V * power(b, r) - a1 + g)
    center = 2 * V * power(b, r) - B
    assert points[1] == (center - a2, center - a2 + g2)
    assert points[2][1] - points[2][0] == g3
    assert not g3 or points[2][1] % modulus == power(b, R) - 1
    assert X == Y
    return g3 // D, n


def test_edges():
    rng = Random(170592)
    results = {0: 0, -1: 0, -2: 0}
    changed = 0
    for b in (3, 4, 5, 6, 8, 9):
        D = b - 1
        for j in range(4):
            k = 18 * b ** 4 + 1900 + 7 * j
            p = 25 * k // 12 if j != 3 else k + 7
            P = power(b, p)
            t = 19 * k // 20
            # Low or high weight of the first prefix, extreme high field
            # in the incoming drift and a nearly full-sized carry.
            if j == 0:
                U, low = 1, P - power(b, t) - power(b, k) - 1
            elif j == 1:
                U, low = power(b, p - k) - 1, P + power(b, k)
            else:
                U = rng.randrange(1, power(b, p - k))
                U += int(U % b == 0)
                low = P + rng.randrange(P)
            for a in (1, D):
                residue = rng.randrange(D)
                z, n = solve(b, p, k, U, a, low, residue)
                results[z] += 1
                changed += int(n != 0)
        power.cache_clear()
    assert all(results.values()) and changed
    return results, changed


def test_junctions():
    """Check placement, observations, low-height meetings and the count."""
    rng = Random(1128)
    total = low_tests = counts = 0
    for b in range(3, 18):
        D = b - 1
        e = 2
        ks = [8]
        for i in range(3):
            ks.append(ks[-1] + rng.randrange(1, 4))
        V = [b ** 10 + 1]
        for k, h in reversed(list(zip(ks, ks[1:]))):
            V.insert(0, V[0] * b ** (h - k) - 1)
        ds = [e + weight(v, b) for v in V]
        origins = [v * b ** k for v, k in zip(V, ks)]
        for i, (Y, Z) in enumerate(zip(origins, origins[1:])):
            J = ds[i] + D * ks[i]
            assert Z - Y == b ** ks[i]
            assert J + 1 == ds[i + 1] + D * ks[i + 1]
            # All displacements available strictly before a straddle are
            # computed from this block and at most one preceding block.
            for x in (Y, Y + 5, Z - D - 1):
                for t in (-b ** 3, -D, -1, 0, D):
                    w = x + t
                    if w >= Y:
                        expected = ds[i] + weight(w - Y, b)
                    elif i == 0:
                        expected = ds[0] - 1 + weight(w - Y + b ** ks[0], b)
                    else:
                        expected = ds[i - 1] + weight(w - origins[i - 1], b)
                    assert weight(w, b) + e == expected
            for u in range(1, D + 1):
                lower = step(b, Z - u, e) - Z
                upper = step(b, Z + D - u, e) - Z
                assert lower == J + 1 - 2 * u
                assert upper == ds[i + 1] + 2 * D - 2 * u
                assert (lower - upper) % D == 0
                total += 1
        P = 96
        for k in range(1, 6):
            count = 0
            for v in range(2 * P):
                height = 0
                if v % b:
                    w = v + b - v % b
                    while w % b == 0:
                        height += 1
                        w //= b
                count += int(height >= k)
                if k != 1:
                    continue
                x, y = step(b, v, 0), step(b, v + D, 0)
                g = abs(x - y)
                if g == 0:
                    continue
                R = (g + 1 + weight(g - 1, b)) // D
                modulus = b ** (R + 1)
                prev = 4 * D * modulus + v
                tau = ((min(x, y) + prev + 2 - b ** R) *
                       pow(D, -1, modulus) - 1) % modulus + 1
                d = prev + 1 - D * tau
                assert step(b, x + d, d) == step(b, y + d, d)
                low_tests += 1
            assert count <= D * ((2 * P + D) // b ** k)
            counts += 1
        power.cache_clear()
    return total, low_tests, counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Residuals in units of D and nonzero adjustments", test_edges())
    print("Straddles, small folds and height counts", test_junctions())
