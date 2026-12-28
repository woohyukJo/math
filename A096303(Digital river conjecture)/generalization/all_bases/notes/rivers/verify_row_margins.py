"""Finite tests for RowMargins. The asymptotic jump estimate is in the note."""
from collections import Counter
from random import Random

from verify_successive_rows import s


def power_scales(b, rng, counts):
    D = b-1
    A, B = (b+2)//3, (3*b+7)//8
    f = b-A-B
    assert f >= 2
    for _ in range(100):
        h = rng.randrange(9, 26)
        P = b**h
        a = D*rng.randint(8, 16)+rng.randint(0, D)
        u = (a-1-B)//D
        Ap = D*u+B
        N = P*b**u
        assert 1 <= a-Ap <= D
        J = rng.randrange(1, 4*D)
        g = (J+a-Ap+D-1)//D
        assert Ap+D*g >= a+J
        E = P//b**g
        assert E > 0
        for i0, V in [(0, f*(P//b)), (N//b**2, (f-1)*(P//b))]:
            y, t = rng.randrange(V), rng.randrange(V)
            i, z = i0+t, V-1-y
            yp = y+s(y, b)+s(i, b)-D*h+B
            assert V-1-yp == z+s(z, b)+A-s(t, b)
            assert yp == y+s(y, b)+Ap-s(N-1-i, b)
            counts["right complements"] += 1
        i = rng.randrange(1, N)
        v = rng.randrange(E)
        z = E-1-v
        vp = v+s(v, b)-B-s(i-1, b)
        assert E-1-vp == z+s(z, b)+Ap+D*g-s(N-i, b)
        counts["last reverse word"] += 1
        V0 = (b*(f-1)-1)*(P//b**2)
        assert V0 < (f-1)*(P//b)
        assert s(V0, b) <= 2*D
        z = rng.randrange(N//b**2)
        assert s(N-1-z, b) == 2*D+s(N//b**2-1-z, b)
        counts["early costs"] += 1
        d = P-D*h+B
        e = rng.randint(0, 3)
        # Only the digit identities need replication here.
        length, shift = rng.randint(2, 15), rng.randint(1, 20)
        rep = (b**length-1)//D
        Y = (rep*b**shift-1)*N*P
        assert s(Y, b)+e == length+e-1+D*shift
        assert s(Y+N*P, b)+e == length+e
        assert (d+1-(d+1-D*shift)) % D == 0
        counts["carry translations"] += 1


def copied_order(b, rng, counts):
    M = b**2
    F = [i+s(i, b) for i in range(4*M)]
    G = []
    for v in F:
        G.append(max(G[-1] if G else 0, v))
    J = G[M]-M
    for _ in range(200):
        z = rng.randrange(2*M)
        p = rng.randrange(M+z+1)
        assert G[p]-F[z] <= M+J
        counts["one-sided steps"] += 1
    height = max(1, 2*b)
    G2 = [0]
    def envelope(x):
        for i in range(len(G2), x+1):
            G2.append(max(G2[-1], i+s(i, b)))
        return G2[x]
    u = 2
    for a in range(1, b+1):
        x = peak = height
        for t in range(b**u-1, 0, -1):
            x = max(height, envelope(x)+a-s(t, b))
            peak = max(peak, x)
        last = max(height, envelope(x)+a)
        assert last <= peak+a+(b-1)*len_digits(peak, b)
        counts["omitted clock zero"] += 1


def len_digits(x, b):
    k = 0
    while x:
        k += 1
        x //= b
    return k


def exceptional_indices(rng, counts):
    for h in (32, 50, 89, 132):
        # Use proxy exponents to test the union and both endpoints of a jump.
        levels = sorted({rng.randrange(1, 3*h) for _ in range(6)})+[4*h]
        bad = set()
        for k in levels:
            bad.update(range(k-2, k+3))
        assert len(bad) <= 5*len(levels)
        for i in range(h, 2*h):
            if i in bad:
                continue
            j = next(j for j, k in enumerate(levels) if k > i)
            assert levels[j] > i+2
            assert j == 0 or levels[j-1] < i-2
            counts["jump indices"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    res, rng = Counter(), Random(255)
    for b0 in range(11, 36):
        power_scales(b0, rng, res)
        copied_order(b0, rng, res)
    exceptional_indices(rng, res)
    print(dict(res))
