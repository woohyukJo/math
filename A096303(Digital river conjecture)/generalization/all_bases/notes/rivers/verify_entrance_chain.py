"""Apply one physical entrance argument to all the SmallBases data.
The inputs concerning thresholds and passages are proved by the five
certificate families. This program checks their common use in the blocks."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import gcd

from verify_short_carry import DEPTH, Grid, cycles


def full_part(ell, b):
    t = ell
    while gcd(t, b) > 1:
        t //= gcd(t, b)
    return ell//t


def profiles():
    import verify_small_bases as inventory
    # b, d0, C, lower floors, early at these floors, speed bounds,
    # low endpoint widths. The width 3 uses a supported line at C.
    for b, x, a in inventory.verify_short_carry.CASES:
        G = full_part(dict(cycles(b))[x], b)
        yield b, x, a, [a]*G, [True]*G, [a+5]*G, [1]*G
    for (b, x), row in inventory.verify_orbit_windows.load().items():
        ell, C, g, p, m, k, groups = row
        G = len(groups)
        lo = [a for a, _, _ in groups]
        use = [a == A for a, A, _ in groups]
        yield b, x, C, lo, use, [g]*G, [1]*G
    for b, x, C, lo, groups, speed, _, _ in inventory.verify_neighbor_floors.CASES:
        G = len(lo)
        use = [a == C or i in groups for i, a in enumerate(lo)]
        yield b, x, C, lo, use, speed*(G//len(speed)), [1]*G
    for b, x, lo, _, g, _ in inventory.verify_centered_cells.CASES:
        G = len(lo)
        yield b, x, max(lo), lo, [True]*G, [g]*G, [1]*G
    u = inventory.verify_missed_cell
    yield u.B, u.X, u.C, [u.A], [False], [u.G], [3]


def direct(b, p, u, v, w):
    # Largest grid point with L(z) z^p <= 1.
    den = 10000
    lo, hi = 0, den
    while lo+1 < hi:
        j = (lo+hi)//2
        if (den**b-j**b)*j**p <= (den-j)*den**(p+b-1):
            lo = j
        else:
            hi = j
    if not lo:
        return False
    j = lo
    assert (den**b-j**b)*j**p <= (den-j)*den**(p+b-1)
    # Higher exponents in BernoulliLines.
    assert b*b//2-(b+2)//3-p >= p
    return (den**v-j**v)*den**(u+b-v) < j**(u+w)*den**(b-w)-j**(u+b)


@cache
def test(b, p, u, v, w):
    assert 0 <= u < b and 1 <= v < b and 1 <= w < b and p >= 3
    if direct(b, p, u, v, w):
        return 1
    weights = []
    for r in map(Q, (".40", ".75", ".82", ".85", ".90", ".948", ".97")):
        if (1-r**b)/(1-r)*r**(b*b//2-(b+2)//3-p) < 1:
            weights.append(r)
    assert weights
    for k in (3, 4):
        grid = [Grid(b, z, p, u, k) for z in weights]
        height = w*b**(DEPTH-1)
        for j in range(v*b**(k-1)):
            height = min(a.upper(height, j) for a in grid)
            if height == b**DEPTH:
                break
        else:
            return k
    raise AssertionError((b, p, u, v, w))


def requirements(b, x, C, lower, exact, speeds, widths):
    G = full_part(dict(cycles(b))[x], b)
    assert G == len(lower) == len(exact) == len(speeds) == len(widths)
    fast = min(b-2, (b+1)//2+8)
    bottom = min(lower)
    assert 4*bottom >= -b and max(lower) <= C <= (b+2)//3
    assert b+bottom-2 >= fast and min(speeds) >= C+3
    marked = [ok or w == 3 for ok, w in zip(exact, widths)]
    spare = [int(ok and a == C-1) for ok, a in zip(exact, lower)]

    def length(j, i):
        v = min(b-1, b+C+j-fast)
        if j == 1 and not spare[(i+2) % G]:
            v = min(v, 1+spare[(i+1) % G])
        return v

    def retained(j, i):
        return marked[i] and j+C-lower[i] <= length(j-1, i)

    def works(h):
        return all(any(retained(h-r, (i+r) % G) for r in range(h-1))
                   for i in range(G))

    J = next(h for h in range(2, G+3) if works(h))
    assert J+C-bottom+2 <= b
    assert min(length(j, i) for j in range(1, J) for i in range(G)) >= 1
    checks = []
    for i in range(G):
        a, p = lower[i], speeds[i]-lower[i]
        checks.append((b, p, C-a, C+2-a, 1))
        checks.append((b, p, C+J-1-a, C+J-1-lower[(i+1) % G], widths[i]))
    return J, checks


def chain(b, x, C, lower, exact, speeds, widths):
    J, checks = requirements(b, x, C, lower, exact, speeds, widths)
    return J, max(test(*args) for args in checks)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    import verify_small_bases as inventory
    inventory.inventory()
    rows = list(profiles())
    expected = {(b, x) for b in range(inventory.LO, inventory.HI+1)
                for x, _ in inventory.representatives(b)}
    counts, modes = Counter(), Counter()
    for row in rows:
        expected.remove(row[:2])
        j, k = chain(*row)
        counts[j] += 1
        modes[k] += 1
    assert not expected
    print("Initial block and number of cycles", sorted(counts.items()))
    print("Largest mesh order (1 for one weight)", sorted(modes.items()))
    print("Groups, distinct tests", sum(len(r[3]) for r in rows), test.cache_info().currsize)


if __name__ == "__main__":
    main()
