"""ExitTiles and TileRanks. Only finite combinatorics and identities are tested."""

from collections import Counter
from itertools import combinations
from random import Random

from verify_exit_stream import digit_sum as s, first_exit


def kappa(n, T):
    diffs = {(x-y) % n for x in T for y in T if x != y}
    colors = []

    def try_color(i, total):
        if i == n:
            return True
        for c in range(min(total, max(colors, default=-1)+2)):
            if any(colors[j] == c and (i-j) % n in diffs for j in range(i)):
                continue
            colors.append(c)
            if try_color(i+1, total):
                return True
            colors.pop()
        return False

    return next(k for k in range(len(T), n+1) if try_color(0, k))


def tiles(n, T):
    if n % len(T):
        return False
    # Any set of translation centers can itself be shifted to contain zero.
    for extra in combinations(range(1, n), n//len(T)-1):
        shifts = (0,) + extra
        if len({(c-t) % n for c in shifts for t in T}) == n:
            return True
    return False


def cyclic(n, counts):
    for k in range(1, n+1):
        for T in combinations(range(n), k):
            if T[0]:
                continue
            r = kappa(n, T)
            assert k*((n+r-1)//r) <= n
            assert tiles(n, T) == (r == k)
            counts["tiles" if r == k else "non-tiles"] += 1


def prefixes(b, rng, counts):
    D = b-1
    m = D
    while m % 2 == 0:
        m //= 2
    ell = 1
    while (pow(2, ell, m)-1) % m:
        ell += 1
    # Use a model width and a short block for exact digit arithmetic.
    eps_den = 10*b
    for _ in range(60):
        A = rng.randrange(-b, b)
        p = 16
        L = b**p
        Uhigh = rng.randrange(L**2)
        U = Uhigh*b + (A-2-s(Uhigh, b)) % D
        assert s(U, b) % D == (A-2) % D
        d0 = L-D*p-b
        d = d0-s(U, b)
        assert d >= 2 and (d+A-2) % D == 0
        upper = rng.randrange(L//(3*eps_den), L//(2*eps_den))//b
        j = rng.randrange(ell)
        i = upper*b+(j-upper*b) % ell
        v = L//(3*eps_den)
        H = U*L**2+i*L+v
        # Filling the lowest digits to make H=Dh does not change either test.
        H -= H % D
        v = H % L
        assert L <= 4*eps_den*v and 2*eps_den*v <= L
        assert (H//L) % L == i and i % ell == j and eps_den*i < L
        x = H+rng.randint(-L//(20*eps_den), L//(20*eps_den))
        local = x-U*L**2
        assert 0 <= local < L**2 and abs(local-i*L)*eps_den <= L
        assert x+s(x, b)+d == U*L**2+local+s(local, b)+d0
        assert (x+d-local-d0) % D == 0
        z = (pow(2, -i, m)*(x+d)-d0) % m
        assert (pow(2, i, m)*(U*L**2+z+d)-x-d) % m == 0
        counts["two digit choices"] += 1


def finite_children(b, counts):
    D = b-1
    for k in range(4, 7):
        for d in range(2, 7):
            J = d-1+D*k
            if J > b**(k-2):
                continue
            first = {first_exit(b, d, k, x) for x in range(J)}
            prev_size = None
            for offset in range(1, 3):
                a = d-1+D*offset
                image = {first_exit(b, a, k-offset, x) for x in range(J)}
                assert len(first) <= len(image)
                if prev_size is not None:
                    assert prev_size <= len(image)
                prev_size = len(image)
                counts["upper rank tests"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    random = Random(70)
    for length in range(2, 12):
        cyclic(length, tally)
    for base in range(3, 50):
        prefixes(base, random, tally)
        if base <= 7:
            finite_children(base, tally)
    print(dict(tally))
