"""Finite schedule checks for SharpPassage. Units of time are Q or R."""
from collections import Counter
from math import log
from random import Random

from verify_integer_periods import capacities, staircase


def digits(x, b):
    assert x >= 0
    n = 0
    while x:
        x, v = divmod(x, b)
        n += v
    return n


def schedule(gen, stats):
    for J in (12, 27, 75, 330, 1011, 2048):
        Y, k, M = staircase(J)
        W = Y[0]-J//4
        b = 2*W+15
        start = list(range(J, min(W, J+30)))+[W-1, W-2]
        start += [gen.randrange(J, W) for _ in range(45)]
        for p in start:
            i = u = 0
            while (d := p+i-u) < W:
                v0 = int(u > 0)
                v = v0
                z = d-v
                n = 0
                while z >= J:
                    v += M[z]+1
                    n += 1
                    z -= M[z]
                    assert 0 <= z == d+n-v and v < b
                    stats["subperiods"] += 1
                assert n == k[d-v0]
                assert v <= W+J+1
                assert d+n >= Y[M[d]-1]
                i += n+1
                u += 1
            assert u <= M[p] and 2 <= i < b
            # The restart itself costs R+30. One extra clock in SpeedB.
            R = b**3
            assert u*b*R+R+30+(b-i)*R+1 <= (M[p]+1)*b*R
            stats["last periods"] += 1


def prefixes(gen, stats):
    for _ in range(6000):
        b = gen.randrange(23, 260)
        Q = b**gen.randrange(3, 10)
        R = Q//b
        D = b-1
        i, u, v = [gen.randrange(b) for _ in range(3)]
        a = gen.randint(-b, b)
        t = gen.randrange(Q)
        x = gen.randrange(-Q, Q)
        signed = digits(x % Q, b)+x//Q
        if i:
            assert digits(i*Q+x, b) == i+signed
        dt = digits(u*Q+v*R+t, b)-digits(t, b)
        assert dt <= u+v and (dt-u-v) % D == 0
        assert ((i*Q+x)-(u*Q+v*R+t)+a-1-(x-t+a+i-u-v-1)) % D == 0
        stats["prefix translations"] += 1


def decreasing(gen, stats):
    for _ in range(600):
        W = gen.randrange(10, 90)
        steps = sorted((gen.randint(1, 12) for _ in range(W)), reverse=True)
        k, F = capacities(steps, 90)
        for start in range(W):
            z = start
            h = 0
            while z >= steps[z]:
                z -= steps[z]
                h += 1
            assert h == k[start]
            for q in (start, gen.randint(0, start)):
                assert F[start] <= F[q]
                assert F[start] <= 1+F[min(W, q+k[q])]
            stats["group dominance"] += 1


def scale():
    # Diagnostic values only. The proof uses inequalities on whole arrays.
    for J in (100, 1000, 10000, 100000):
        Y, _, _ = staircase(J)
        value = Y[0]/J-log(J)
        print(J, Y[0], round(value, 8))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(174)
    counts = Counter()
    schedule(rng, counts)
    prefixes(rng, counts)
    decreasing(rng, counts)
    print(dict(counts))
    scale()
