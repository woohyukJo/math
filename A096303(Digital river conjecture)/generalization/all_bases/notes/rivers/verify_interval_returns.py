"""Consecutive interval transfers and common colorings of small cycles."""
from collections import Counter
from itertools import combinations

from verify_cyclotomic_ranks import complements
from verify_shared_colors import rainbow


def colorings(n, T):
    # Every class E has E+(-T)=G. Anchor symmetry by using the
    # first still uncolored position as the next representative.
    r = len(T)
    negative = tuple(-v % n for v in T)
    shapes = list(complements(n, negative))

    def fill(left, gamma, color):
        if not left:
            assert color == r and rainbow(T, gamma)
            yield tuple(gamma)
            return
        anchor = min(left)
        for E in shapes:
            sites = {(anchor+x) % n for x in E}
            if sites <= left:
                for i in sites:
                    gamma[i] = color
                yield from fill(left-sites, gamma, color+1)
    yield from fill(set(range(n)), [-1]*n, 0)


def tri(n):
    return {k*(k+1)//2 % n for k in range(2*n)}


def run(n, d):
    U = {(v+k) % n for v in tri(n) for k in range(d)}
    if len(U) == n:
        return n
    a = largest = 0
    for k in range(2*n):
        a = a+1 if k % n in U else 0
        largest = max(largest, a)
    return largest


def check_step(T, a, d, stats):
    b = a[1:d+1]+a[d:]
    if not rainbow(T, b):
        return False
    n, q, c = len(a), len(a)//len(T), a[0]
    assert c == a[d] == b[d-1] == b[d]
    assert d % q
    for gamma in (a, b):
        assert set(gamma[:d]) & set(gamma[d:]) == {c}
        assert gamma[:d].count(c) == d % q
    stats["single steps"] += 1
    return True


def chains(n, T, gamma, d, stats):
    q, r = n//len(T), len(T)
    # Translating gamma accounts for all initial shifts of the edge set.
    for delta in [-1, 1]:
        a = gamma
        for j in range(1, 2*n+1):
            z = delta*j
            b = tuple(a[(i+z+int(i < d)) % n] for i in range(n))
            if not rainbow(T, b):
                break
            a = b
        else:
            assert r == 1 or q > run(n, d) >= 2*d
            assert a == tuple(gamma[(i+delta*n*(2*n+1)) % n] for i in range(n))
            stats["compatible chains"] += 1
            continue
        assert any(gamma[(delta*v+k) % n] != gamma[(delta*v+k+1) % n]
                   for v in tri(n) for k in range(d))
        stats["excluded chains"] += 1


def test_small(stats):
    for n in range(2, 13):
        for r in range(2, n+1):
            if n % r:
                continue
            for tail in combinations(range(1, n), r-1):
                T = (0, *tail)
                for gamma in colorings(n, T):
                    for d in range(1, n):
                        check_step(T, gamma, d, stats)
                        if 2*d <= n:
                            chains(n, T, gamma, d, stats)


def arithmetic(stats):
    for n in range(2, 201):
        m = n
        while m % 2 == 0:
            m //= 2
        t = tri(m)
        assert tri(n) == {i for i in range(n) if i % m in t}
        for d in range(1, n//2+1):
            assert run(n, d) >= min(n, d*(d+3)//2)
            stats["run lengths"] += 1
    assert tri(6) == {0, 1, 3, 4}
    assert run(6, 1) == 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    test_small(counts)
    arithmetic(counts)
    assert counts["compatible chains"] > 0
    print(dict(counts))
