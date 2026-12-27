"""Local identities in ExactAttainment, AlignedDeficits and CriticalLaunches.

Use ordinary digit sums as a reference, including for unequal powers in
space and time. The checks do not decide a threshold or a limiting speed.
"""
from collections import Counter
from random import Random

from verify_weighted_boost import digits as s, signed


def val(x, b):
    assert x > 0
    n = 0
    while x % b == 0:
        n += 1
        x //= b
    return n


def F(x, b):
    return x+s(x, b)


def cells(b, v, rng, tally):
    D = b-1
    for _ in range(150):
        r = rng.randrange(9, 26)
        n = r+rng.randrange(2, 10)
        S, L = b**r, b**(r+v)
        q = rng.randrange(1, b**5)
        j = (q*b+rng.randrange(1, b))*b**rng.randrange(5)
        I, Y = j*S, j*L
        assert (I-Y) % D == 0
        a = rng.randint(-b, b)
        i, d = rng.randrange(S), rng.randrange(L)
        x, t = Y-1-d, I+i
        out = F(x, b)+a-s(t, b)
        assert Y-1-out == F(d, b)+1-a-D*(v+val(j, b))-s(S-1-i, b)
        for z in (-1-d, rng.randrange(L)):
            for w in (i, i-S):
                src, time = Y+z, I+w
                actual = F(src, b)+a-s(time, b)-Y
                want = (z+signed(z, r+v, b)+a-signed(w, r, b)
                        +D*val(j, b)*((z < 0)-(w < 0)))
                assert actual == want
                assert (actual-w-1+a-1-2*(src-time+a-1)) % D == 0
                tally["unequal orders"] += 1
        if j % b:
            assert s(x, b)-s(t, b) == D*(r+v)-1-s(d, b)-s(i, b)
            tally["regular pivot"] += 1
        tally["reverse strip"] += 1

        U, P = b**n, b**(n-rng.randrange(1, 6))
        y, t = rng.randrange(P), rng.randrange((b-1)*U)
        assert F(P+y, b)+a-s(U+t, b)-P == F(y, b)+a-s(t, b)
        assert (P-U) % D == 0
        tally["fixed fraction barrier"] += 1


def launch(b, v, rng, tally):
    D = b-1
    for _ in range(45):
        n = rng.randint(62, 128)
        H = D*n
        a, tau, w = rng.randint(-b//5, b//5), rng.randrange(1, 7), rng.randrange(7)
        r = H-2-a-F(w, b)-s(tau-1, b)
        z = w
        for i in range(-tau, 0):
            z += signed(z, n+v, b)+a-signed(i, n, b)
            if i > -tau:
                r = F(r, b)-a-D*v-s(-1-i, b)
            assert r >= 0 and -1-z == r
            tally["early deficit"] += 1
        z += signed(z, n+v, b)+a
        R = F(r, b)-H+1-D*v-a
        assert R == -1-z
        z += signed(z, n+v, b)+a-1
        if R >= 0:
            assert z == H+D*v+a-3-F(R, b)
            tally["reflected second step"] += 1
        else:
            assert z == F(-1-R, b)+a-1
        assert (z-2+a-1-4*pow(2, tau, D)*(tau+w+a-1)) % D == 0
        e = rng.randrange(300)
        assert (-1-e+signed(-1-e, n+v, b)+a
                == H+D*v+a-2-F(e, b))
        tally["miss progression"] += 1


def collision(b, rng, tally):
    D = b-1
    for _ in range(150):
        g = D*rng.randrange(1, 80)
        q, rem = divmod(g+1+s(g-1, b), D)
        assert rem == 0 and b**q > g
        X = rng.randrange(1, 90)*b**(q+1)+b**q-g
        assert F(X, b) == F(X+g, b)
        f = rng.randrange(1, 100)
        j = (-f) % D+D*rng.randrange(1, 60)
        lam, rem = divmod(2+F(f-1, b)+F(j, b), D)
        assert rem == 0 and b**lam > max(f, j)
        U = ((b**5-1)//D)*b**lam
        assert F(U-f, b) == F(U+j, b)
        tally["pair folds"] += 2

    for n in (90, 10**4, 10**8, 10**40):
        for r in (10, 16, n//4, n//2, n):
            assert r**5 <= 100*n or r**12 > 100*n
            tally["endpoint split"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    gen = Random(90)
    for radix in (3, 4, 5, 7, 8, 10, 12, 18, 21, 64, 101):
        for exponent in (-5, -2, -1, 0, 1, 3):
            cells(radix, exponent, gen, counts)
            launch(radix, exponent, gen, counts)
        collision(radix, gen, counts)
    print(dict(counts))
