"""Prefix identities and sampling counts used in PowerActivation."""
from collections import Counter
from random import Random


def s(x, b):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def trial(b, rng, counts):
    D = b-1
    for _ in range(70):
        C = rng.randrange(-D, (b+2)//3+1)
        p = (b+2)//3-C+1
        h = rng.randrange(13, 23)
        P = b**h
        u = rng.randrange(2, 6)
        T = P*b**u
        H = D*h
        d = P-H-C
        t = rng.randint(1, 6)
        V = b*(b+3)+rng.randrange(1, b)
        for q in set((1, D, rng.randint(1, D))):
            y = V*b**t-q
            assert y % b
            assert s(y, b) == s(V, b)+D*t-q
            assert s(y-1, b) == s(y, b)-1
            for a in set((0, q-1, rng.randrange(q))):
                assert s(y+a, b) == s(y, b)+a
                assert s((y+a)*T*P+P-1, b) == s(y, b)+a+H
            assert s(y+q, b) == s(V, b)
            counts["multiplier"] += 1
        l = rng.randrange(5, h)
        x = rng.randint(1, P-1)
        M = b**(h-l)
        if s(x//M, b) >= p:
            B = P
            while s(x//B, b) < p:
                B //= b
            j = x//B
            j -= s(j, b)-p
            z = j % b
            assert z > 0 and s(j, b) == p
            Y = (j+b-z)*B
            assert s(Y, b) <= p and Y <= P and Y % M == 0
            assert j*B <= x < Y
            for k in (0, (b-z)*B-1, rng.randrange((b-z)*B)):
                assert s(j*B+k, b) == p+s(k, b)
                assert C+s(j*B+k, b)-s(T+k, b) == (b+2)//3
            counts["parent"] += 1
        k = rng.randrange(2, h)
        B = b**k
        j = rng.randrange(1, b**(h-k))
        if j % b == 0:
            j -= 1
        Y = j*B
        A = b//2+3
        w = s(Y, b)
        new = P-H-(A-w)
        clock = rng.randrange(B//b)
        for z in (0, -1, -B, B-1, rng.randrange(-B, B)):
            v = Y+z
            x0 = (clock+1)*P-1-v
            sigma = s(z % B, b)+z//B
            z1 = z+sigma+A-s(clock, b)
            assert x0+s(x0, b)+new == (clock+2)*P-1-Y-z1
            assert (x0+new+z-clock+A-1) % D == 0
            counts["signed"] += 1
        w = rng.randrange(1, 17)
        g = rng.randrange(1, 11)
        l = rng.randrange(60, 101)
        pos = rng.sample(range(l), w)
        Y = sum(rng.randint(1, D)*b**r for r in pos)
        bad = 0
        for r in range(g, l+1):
            if Y % b**r >= b**(r-g):
                bad += 1
        assert bad <= w*g
        counts["lost scales"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(284), Counter()
    for b in range(11, 46):
        trial(b, rng, counts)
    print(dict(counts))
