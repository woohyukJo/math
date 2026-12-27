"""Integer checks for the two orders of FastRecords and the one-unit lift."""
from collections import Counter
from random import Random

from verify_weighted_boost import digits as s, signed


def transfer(b, rng, counts):
    D = b-1
    for _ in range(300):
        n = rng.randrange(3, 20)
        T, B = b**n, b**(n+1)
        j = rng.randint(1, D)
        t = rng.randrange(-T, T)
        z = rng.randrange(-B, B)
        a = rng.randrange(-b//10, b//2+5)
        x = j*B+z
        clock = j*T+t
        out = x+s(x, b)+a-s(clock, b)
        assert out-j*B == z+signed(z, n+1, b)+a-signed(t, n, b)
        assert (x-clock+a-1-z+t-a+1) % D == 0
        assert (out-clock-1+a-1-2*(z-t+a-1)) % D == 0
        counts["signed cells"] += 1

        z = -1-rng.randrange(min(B, 100))
        x1 = z+signed(z, n+1, b)+a
        assert x1 == D*(n+1)+a-2-(-1-z+s(-1-z, b))
        assert (x1+a-2-2*(z+a-1)) % D == 0
        counts["clock one"] += 1


def gaps(b, rng, counts):
    D = b-1
    for _ in range(150):
        q = rng.randint(1, 18)
        z = D*q
        k, r = divmod(1+z+s(z-1, b), D)
        assert not r and z < b**k
        V = rng.randint(1, b**4)
        x = V*b**(k+1)+b**k-z
        assert x+s(x, b) == x+z+s(x+z, b)
        counts["same tag"] += 1
    for w in range(1, b*b+1, D):
        assert w+s(w, b) <= b*b+1
        counts["one unit"] += 1


def ceilings(b, rng, counts):
    D = b-1
    W = b*b
    n = b//10
    assert D*(n+1)+2*b < 12*W//100
    assert (b//4)*b+7*b+b//2 < 27*W//100
    for y in (7*b-1, 7*b, 7*b+b//2, 6*b-1, 0):
        assert y+s(y, b)-6*b//10 <= 7*b+b//2
    for _ in range(300):
        q = rng.choice([n, n+1, 2*n, rng.randrange(n, b**10)])
        M = max(W+1, D*q+2*b)
        l, R = 1, b
        while R < M:
            R *= b
            l += 1
        high = R//b
        m = (M+high-1)//high
        Y = m*high if m <= (b+4)//5 else R
        assert M <= Y <= 5*M and s(Y, b) <= (b+4)//5
        assert Y+3*b*D*l <= 30*M
        assert 30*M <= 400*D*q
        v = rng.randint(0, 30*M)
        i = 0
        while v >= 0:
            assert s(v, b)+s(i, b)+1+b < D*q//2
            v += s(v, b)+1-D*q+b//100+s(i, b)
            i += 1
            assert i < 2000
        counts["wait and return"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(138)
    stats = Counter()
    for base in (4, 7, 10, 13, 30, 61, 128, 1000):
        transfer(base, gen, stats)
        gaps(base, gen, stats)
    for base in (10000, 23457, 10**6, 10**9+7):
        ceilings(base, gen, stats)
    print(dict(stats))
