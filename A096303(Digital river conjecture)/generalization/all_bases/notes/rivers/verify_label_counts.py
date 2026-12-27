"""Compare label counts with direct cycle traversal for small moduli."""
from collections import Counter
from math import gcd


def divisors(n):
    for d in range(1, n+1):
        if n % d == 0:
            yield d


def order(d):
    a, i = 2 % d, 1
    while a != 1 % d:
        a, i = (2*a) % d, i+1
        assert i <= d
    return i


def labels(m):
    seen = set()
    result = Counter()
    for v in range(m):
        if v in seen:
            continue
        x, length = v, 0
        while x not in seen:
            seen.add(x)
            x, length = 2*x % m, length+1
        assert x == v
        result[length] += 1
    assert len(seen) == m
    return result


def main():
    limit = 4096
    counts = Counter()
    two = set()
    for m in range(1, limit, 2):
        actual = labels(m)
        ds = list(divisors(m))
        formula = Counter()
        M = order(m)
        for d in ds:
            phi = sum(gcd(d, x) == 1 for x in range(d))
            a = order(d)
            assert M % a == 0 and phi % a == 0
            assert phi*M <= m*a
            formula[a] += phi//a
            counts["divisors"] += 1
        assert formula == actual and M == max(actual)
        L = sum(actual.values())
        assert m <= L*M <= len(ds)*m
        assert (L == 2) == (len(ds) == 2 and M == m-1)
        step = m
        while step < limit:
            if L == 2:
                two.add(1+step)
            counts["bases"] += 1
            step *= 2
    independent = set()
    for d in range(3, limit, 2):
        if any(d % x == 0 for x in range(2, int(d**0.5)+1)):
            continue
        if len({pow(2, j, d) for j in range(d-1)}) == d-1:
            j = d
            while j < limit:
                independent.add(j+1)
                j *= 2
    assert two == independent
    assert counts["bases"] == limit-1
    print(dict(counts), "two-label bases:", len(two))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
