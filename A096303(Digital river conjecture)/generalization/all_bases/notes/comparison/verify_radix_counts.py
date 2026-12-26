"""Local identities and finite counts for QuantitativeImages and RadixCount."""

from collections import Counter
from itertools import product
from random import Random

from verify_critical_passages import s


def changes(b, rng, stats):
    D = b-1
    v = b*b
    m0 = 20*b
    for _ in range(36):
        p = rng.randint(2, 5)
        U = b**p
        # The suppressed leading word can be arbitrary if its last digit is 1.
        I = (b*rng.randrange(1, b**3)+1)*b**m0*U
        Y = b*(I-U)
        A = b+rng.randint(-b//5, b//5)
        assert 22*b >= m0+4 and A+D*m0-1 >= 10*v
        for z in (0, b*U-1, rng.randrange(b*U)):
            i = rng.randrange(U//b)
            left = z+s(Y+z, b)+A-s(I+i, b)
            right = z+s(z, b)+A+D*m0-1-s(i, b)
            assert left == right
            stats["closer pivot"] += 1
        r = rng.randrange(b*U)
        t = rng.randrange(I-U, I)
        y = Y-1-r
        shifted_out = y+s(y, b)+A-1-s(t-U, b)
        assert Y-1-shifted_out == r+s(r, b)-A+1-D-s(I-1-t, b)
        assert s(t, b) <= 1+s(t-U, b)
        stats["shifted reverse"] += 1
        k = rng.randint(5, 10)
        W = rng.randint(1, b-1)*b**k
        T = W//v
        i = rng.randrange(T-b**(k-2), T)
        r = rng.randrange(b**k)
        out = W-1-r+s(W-1-r, b)+10*v-s(i, b)
        assert W-1-out == r+s(r, b)-2*D-10*v-s(T-1-i, b)
        stats["square speed"] += 1


def blocks(b, rng, stats):
    D = b-1
    h = rng.randrange(4, 9)
    P = b**h
    Q = P//b
    C = rng.randrange(-b//6, b//8+1)
    A = (79*b)//100
    q = C+D-1-A
    if not 1 <= q < b-5:
        return
    # The prefix identity only needs a nonzero units digit.
    V = rng.randint(1, b**4)*b+rng.randint(1, D)
    d = P-D*h-A
    e = d-s(V, b)
    assert e >= 0
    for j in (1, q, q+1, q+4, q+5):
        local = P-D*h-(C-q-1+j)
        assert local == e+s(V*b-j, b)
        a = rng.randrange(P**2)
        assert e+s((V*b-j)*P**2+a, b) == local+s(a, b)
        stats["prefix choices"] += 1
    for _ in range(100):
        x = rng.randrange(P-(q+1)*Q)
        t = rng.randrange(P)
        Y = (q+1)*Q
        assert s(x+Y, b)+C-q-1-s(t, b) == s(x, b)+C-s(t, b)
        assert (x+Y-t+C-q-2-(x-t+C-1)) % D == 0
        stats["next reset"] += 1
        k = rng.randint(1, b//3)
        d1 = rng.randint(k+1, b)
        d2 = rng.randint(k+1, b)
        x = rng.randrange(-Q, k*Q)
        t = rng.randrange(-Q, k*Q)
        # Same signed start and number k of remaining cells.
        f = lambda d: s((d-k)*Q+x, b)-s((d-k)*Q+t, b)
        assert f(d1) == f(d2)
        stats["relative deficits"] += 1


def terminal_counts(stats):
    for n in range(1, 6):
        for f in product(range(-1, n), repeat=n):
            start = set(range(n))
            iterates = [start]
            for k in range(n+1):
                iterates.append({f[x] for x in iterates[-1]}-{-1})
            for k in range(1, n+1):
                for j in (0, 1):
                    terminals = sum(f[x] < 0 for x in iterates[k-1+j])
                    assert terminals*k <= len(iterates[j])-len(iterates[k+j])
                    stats["component charges"] += 1


def binary_changes(stats):
    assert 7**3*8**24 < 2**16*7**24
    for m in range(3, 325, 2):
        for x in range(1, m):
            r = x
            for i in range(1, m.bit_length()):
                digit = (2*r)//m
                after = 2*r % m
                second = (2*after)//m
                assert (digit != second) == (m <= 4*r < 3*m)
                assert (digit == second) or 4*min(r, m-r) >= m
                r = after
                stats["binary turns"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(61)
    stats = Counter()
    for radix in range(4, 28):
        changes(radix, rng, stats)
    for radix in range(50, 400):
        blocks(radix, rng, stats)
    terminal_counts(stats)
    binary_changes(stats)
    print(dict(stats))
