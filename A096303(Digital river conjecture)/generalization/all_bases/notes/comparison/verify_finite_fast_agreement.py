"""Elementary checks used in FiniteFastAgreement, with symbolic repunit length."""
from collections import Counter
from itertools import combinations
from random import Random

from verify_speed_b_records import F, s


def collisions(b, v, a, rng, stats):
    D = b-1
    m = D
    while not m % 2:
        m //= 2
    p = D//m
    phase = [p]
    while phase[-1]*2 % D != p:
        phase.append(2*phase[-1] % D)
    records = {1: (a-2-p) % D}
    for lead in range(1, 8):
        w = (phase[-lead % len(phase)]-lead-a+1) % D
        records[-lead] = w
        assert pow(2, lead, D)*(lead+w+a-1) % D == p

    def offset(gamma, N, U):
        if gamma == 1:
            y = U+D*v+a-2-F(records[1], b)
            assert y >= 0
            return y+N+s(y, b)+a-1
        r = U-2-a-F(records[gamma], b)-s(-gamma-1, b)
        for i in range(gamma+1, 0):
            assert r >= 0
            r = F(r, b)+N-a-D*v-s(-1-i, b)
        z = U+D*v+a-2-N-F(r, b)
        assert z < 0
        return U+D*v+a-3-F(-1-z, b)

    for i, j in combinations(sorted(records), 2):
        M = 100*b**3
        last = 0
        for k in range(1, 5):
            N = 2*D*(M**20)**k
            U = N//2 if j == 1 else -(i+j)*(N//2)
            f, y = -offset(i, N, U), offset(j, N, U)
            assert N//3 <= f <= 4*M*N and N//3 <= y <= 4*M*N
            assert (f+y) % D == 0
            lam, rem = divmod(2+F(f-1, b)+F(y, b), D)
            assert rem == 0 and lam > (20*M**3*N).bit_length()
            # The repunit has length N. After removing the common part
            # J*b**lam + N, these are the two values of F.
            assert D*lam-1-F(f-1, b)-1 == F(y, b)
            assert last < N+lam < 20*M*N
            last = 20*M*N
            stats["unequal kinds or leads"] += 1
    for _ in range(150):
        gap = D*rng.randint(1, 5)
        k, rem = divmod(gap+1+s(gap-1, b), D)
        assert rem == 0 and b**k > gap
        x = rng.randrange(1000)*b**(k+1)+b**k-gap
        assert F(x, b) == F(x+gap, b)
        stats["equal kinds"] += 1


def boosts(b, rng, stats):
    D = b-1
    for _ in range(120):
        v = rng.randint(4, 14)
        U = b**v
        m = 20*b
        # I/U ends with a nonzero digit one followed by m zero digits.
        I = (b*rng.randint(1, 5)+1)*b**m*U
        Y = b*(I-U)
        w = rng.randrange(b*U)
        i = rng.randrange(U//b)
        assert s(Y+w, b)-s(I+i, b) == D*m-1+s(w, b)-s(i, b)
        assert b*I-Y == b*U
        assert D*m-1 >= 10*b**2
        assert m+4 <= 22*b
        assert 4*(U//b) < U
        stats["boost digits"] += 1
    for j in range(1, b):
        assert (j-1)+2*D == s(j*b*b-1, b)
        assert b+b//5+1-2*D <= -((D+1)//2)-3
        stats["late cap"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    rng = Random(158)
    for base in [8, 11, 14, 22, 38]:
        for stride in (0, 1):
            for a in [-2, 1, base-1]:
                collisions(base, stride, a, rng, counts)
    for base in [32, 39, 73]:
        boosts(base, rng, counts)
    print(dict(counts))
