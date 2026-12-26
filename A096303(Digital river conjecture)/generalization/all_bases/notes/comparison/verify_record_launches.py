"""Local launch, phase and clock identities from RecordLaunches.

The synthetic records here need not be admissible at the true first
unit-speed coefficient. The collision tests are finite integer checks.
"""

from collections import Counter
from random import Random

from verify_critical_passages import s


def F(x, b):
    return x+s(x, b)


def early(b, c, tau, w, H):
    v = H-2-c-F(w, b)-s(tau-1, b)
    for i in range(tau-1, 0, -1):
        v = F(v, b)-c-s(i-1, b)
    z = H+c-2-F(v, b)
    assert z < 0
    return H+c-3-F(-1-z, b)


def collide(b, c, tau, w, tally):
    D = b-1
    tag = pow(2, tau, D)*(tau+w+c-1) % D
    x = (tag-c+1) % D
    M = 24*D
    J = (b**M-1)//D

    def distances(power):
        L = J*b**power
        H = L+M//2
        assert H % D == 0
        x2 = F(F(H+x,b)+c,b)+c-1
        z2 = early(b,c,tau,w,H)
        assert (x2+c-3) % D == (z2+c-3) % D == 4*tag % D
        return L-z2, x2-L

    f, j = distances(18)
    assert min(f, j) > 0
    k, rem = divmod(2+F(f-1,b)+F(j,b), D)
    assert not rem and distances(k) == (f, j)
    L = J*b**k
    assert F(L-f,b) == F(L+j,b)
    tally["clock three collisions"] += 1


def miss(b, c, e, tally):
    D = b-1
    tag = (c-2-e) % D
    first = None
    for n in range(20, 40):
        H = D*n
        z1 = H+c-2-F(e,b)
        assert (z1+c-2-2*tag) % D == 0
        assert first is None or z1 == first+D
        first = z1
        a = (tag+1-c) % D + n*D
        y = F(a,b)+c
        n2, rem = divmod(y-c+2+F(e,b),D)
        assert not rem and y == D*n2+c-2-F(e,b)
        tally["one step progressions"] += 1


def cells(b, rng, tally):
    R = b**4
    Q = b*R
    for _ in range(200):
        j = rng.randrange(b-1)
        i = rng.randrange(b)
        u = rng.randrange(R)
        x = rng.randrange((b-1-j)*Q)
        assert s((j+1)*Q+x,b)-s(j*Q+i*R+u,b) == 1-i+s(x,b)-s(u,b)
        z = rng.randrange((b-1-j)*Q)
        assert s((j+1)*Q+x,b)-s((j+1)*Q+z,b) == s(x,b)-s(z,b)
        tally["matched and unmatched cells"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    generator = Random(43)
    for base in range(4, 23):
        cells(base, generator, counts)
        for coef in (-2, 0, 1, 3):
            for value in (0, 1, base, 2*base):
                miss(base, coef, value, counts)
                for lead in (1, 2, 5):
                    collide(base, coef, lead, value, counts)
    print(dict(counts))
