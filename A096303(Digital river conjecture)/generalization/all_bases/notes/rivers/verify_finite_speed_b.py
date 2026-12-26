"""Local identities for FiniteSpeedB and ZeroExit. No asymptotic constants."""

from collections import Counter
from random import Random


def s(x, b):
    assert x >= 0
    t = 0
    while x:
        x, z = divmod(x, b)
        t += z
    return t


def line(b, rng, counts):
    D = b-1
    for _ in range(20):
        delta = rng.randint(1, b//2)
        a = b-delta
        i = rng.randrange(7)
        n = rng.choice((-i, 0, delta, rng.randint(-i, delta)))
        x = b*i+delta+D*n
        while i < 8*b:
            assert 0 <= delta-n < b and x == b*(i+n)+delta-n
            split = s(i+n, b)-s(i, b)-n
            assert split % D == 0
            if n >= 0:
                assert split == -D*int(i < b <= i+n)
            else:
                assert split == D*int((i+n)//b < i//b)
            x += s(x, b)+a-s(i, b)
            n += split//D
            i += 1
            assert x == b*i+delta+D*n and 0 <= x
            counts["line"] += 1
            if not n:
                break
        assert not n
        for j in (i, b**3-1, b**6-1, b**7):
            x = b*j+delta
            assert x+s(x, b)+a-s(j, b) == b*(j+1)+delta
            counts["line continuation"] += 1


def cuts(b, rng, counts):
    D = b-1
    for _ in range(120):
        n = rng.randint(9, 36)
        a = rng.randint(b//2+1, b-1)
        S = b**n
        j = rng.randrange(1, b)
        I, Y = j*(S//b), j*S
        M = S//b**3
        u = rng.randrange(M)
        x = rng.randrange(M)
        assert s(I-M+u, b) == j-1+2*D+s(u, b)
        assert s(Y+x, b) == j+s(x, b)
        gain = s(Y+x, b)+a-s(I-M+u, b)
        assert gain == s(x, b)+a+1-2*D-s(u, b)
        counts["final cell"] += 1
        r = rng.randint(0, 3*D*n)
        assert s(I-1-u, b)-s(Y-1-r, b) == s(r, b)-D-s(u, b)
        for t in range(6):
            if r < 0:
                break
            step = s(Y-1-r, b)+a-s(I+t, b)
            nxt = r+s(r, b)+1-D*n-a+t
            assert r-step == nxt
            r = nxt
            counts["deficit"] += 1
        assert r < 0


def blocks(b, rng, counts):
    D = b-1
    for _ in range(80):
        h = rng.randint(3, 12)
        P, H, A = b**h, D*h, (4*b)//5
        d = P-H-A-1
        p = A*b
        assert s(p-2, b) == A+D-2
        v = rng.choice((p-1, p, rng.randrange(p+1, b*b), b*b))
        a = A+1-s(v, b)
        if v == p-1:
            assert a == 2-D
        elif v == p:
            assert a == 1
        elif v == b*b:
            assert a == A
        else:
            assert a <= 0
        for flip in (False, True):
            i, z = rng.randrange(P), rng.randrange(P)
            j, y = (i+1, -1-z) if flip else (i, z)
            X = v*P**2+j*P+y
            assert (X+d-(j+y+1-a)) % D == 0
            Y = X+s(X, b)+d
            out = (-1-(z+s(z, b)+a-s(i, b)) if flip else
                   z+s(z, b)-a-s(P-1-j, b))
            assert Y == v*P**2+(j+1)*P+out
            counts["signed block"] += 1
        q = P//b
        pos = b**2*P**2+q*P-1-(b-A)
        assert pos < b**(2*h+3) and (pos+d) % D == 0
        i = q-1
        prev = b**2*P**2+(i+1)*P-1-b*i-(b-A)
        assert prev+s(prev, b)+d == pos
        counts["final position"] += 1


def embedding(b, rng, counts):
    D = b-1
    for _ in range(100):
        k = rng.randint(b**4, b**7)
        r = 0
        while b**r < k:
            r += 1
        a = rng.choice((1, k-8*b*r, rng.randint(1, k-8*b*r)))
        h = 0
        while b**(h+1) <= a+D*k-4*b*r:
            h += 1
        P = b**h
        d, u = P-D*h-(4*b)//5-1, 2*h+3
        assert 1 <= d-a <= D*(k-u)
        assert a+D*k < P**2
        assert d+D*u < P**2
        counts["drift embedding"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    rng = Random(66)
    for base in range(17, 128):
        line(base, rng, counts)
        cuts(base, rng, counts)
        blocks(base, rng, counts)
        embedding(base, rng, counts)
    print(dict(counts))
