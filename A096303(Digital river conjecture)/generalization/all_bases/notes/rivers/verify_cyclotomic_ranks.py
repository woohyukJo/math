"""Enumerate cyclic tilings and test primary mask zeros and digit projections."""
from collections import Counter
from itertools import combinations
from math import prod


def levels(n):
    """Store (p, p**(a-1)) for the level (p, a)."""
    p, result = 2, set()
    while n > 1:
        t = 1
        while n % p == 0:
            n //= p
            result.add((p, t))
            t *= p
        p += 1
    return result


def hits(v, indices):
    return {(p, t) for p, t in indices if v % t == 0 and v % (p*t)}


def primary(A, indices):
    selected = set()
    for p, t in indices:
        # Vanishing at a primitive p*t root is equal multiplicity on
        # the p children of each residue modulo t.
        h = Counter(x % (p*t) for x in A)
        if all(h[x] == h[(x+t) % (p*t)] for x in range(p*t)):
            selected.add((p, t))
    assert prod(p for p, t in selected) == len(A)
    assert len({tuple((x//t) % p for p, t in sorted(selected))
                for x in A}) == len(A)
    for x, y in combinations(A, 2):
        assert hits(x-y, selected)
    return selected


def complements(n, A):
    def visit(left, chosen):
        if not left:
            yield chosen
            return
        v = min(left)
        for x in A:
            t = (v-x) % n
            C = {(a+t) % n for a in A}
            if C <= left:
                yield from visit(left-C, (*chosen, t))
    yield from visit(set(range(n))-set(A), (0,))


def tiles(n):
    for r in range(1, n//2+1):
        if n % r:
            continue
        for tail in combinations(range(1, n), r-1):
            A = (0, *tail)
            for B in complements(n, A):
                yield A, B


def main():
    checks = Counter()
    for n in range(2, 21):
        indices = levels(n)
        for A, B in tiles(n):
            S, U = primary(A, indices), primary(B, indices)
            assert S | U == indices and not S & U
            for x, y in combinations(B, 2):
                J = hits(x-y, indices)
                assert J & U
                checks["pairs"] += 1
                if len(J) == 1:
                    assert not J & S
                    checks["prime power pairs"] += 1
            checks["tilings"] += 1
    assert len(list(complements(12, (0, 1)))) == 1
    assert {6, 3, 4, 8, 9}.isdisjoint({1, 11})
    assert set().union(*(hits(v, levels(12)) for v in (6, 3, 4))) == levels(12)
    assert checks["tilings"] == 4431
    print(dict(checks))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
