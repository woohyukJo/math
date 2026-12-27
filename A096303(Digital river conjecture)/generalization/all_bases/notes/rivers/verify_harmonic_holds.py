"""Exact grid arithmetic for HarmonicHolds. No scale cutoff is inferred."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_split_rows import digits


H = [F(0)]
for index in range(1, 401):
    H.append(H[-1]+F(1, index))


def phi(z):
    assert z >= 1
    for k in range(1, len(H)-1):
        if z <= H[k+1]:
            return (1+H[k]-z)/k
    raise ValueError("outside finite harmonic grid")


def times(z, u):
    result = [phi(z+u)]
    while z-result[-1] > 1:
        result.append(result[-1]+phi(z-result[-1]))
    return result


def profiles(counts):
    for k in range(1, 21):
        for j in range(1, 15):
            lam = F(j, 15)
            z = H[k]+lam/(k+1)
            rho = z-H[k]
            l = int(1/rho)
            star = H[l]+1-l*rho-z
            assert star > 0 and phi(z+star) == rho
            t = times(z, 0)
            assert len(t) == k and t[-1] == z-lam
            for i, v in enumerate(t, start=1):
                assert v == z-H[k-i]-lam/(k-i+1)
                counts["remaining coefficient"] += 1
            for u in (star/2, 9*star/10, 101*star/100, 103*star/100):
                t = times(z, u)
                j0 = k-1 if u < star else k
                lam2 = (z-t[0]-H[j0])*(j0+1)
                assert 0 < lam2 < 1
                assert len(t) == j0+1 and t[-1] == z-lam2
                counts["separating depth"] += 1


def physical(b, h, rng, counts):
    P = b**h
    H = (b-1)*h
    for _ in range(16):
        A = rng.randrange(0, min(2*b, P-H-1))
        d = P-H-A
        x = rng.randrange(P)
        t = holds = steps = 0
        y = P-1-x
        while x < P*P:
            assert x == (t+1)*P-1-y and -P <= y < P
            if y < 0:
                raw = y+H+A-digits(t+1, b)-digits(-1-y, b)
                counts["negative depth"] += 1
            else:
                raw = y+digits(y, b)+A-digits(t, b)
            x += d+digits(x, b)
            steps += 1
            if raw >= P:
                holds += 1
                y = raw-P
            else:
                y = raw
                t += 1
            assert x == (t+1)*P-1-y
            assert steps == t+holds
            counts["physical steps"] += 1
        if t == P:
            assert x-P*P == P-1-y and steps == P+holds
            counts["full clock"] += 1
        else:
            assert t == P-1 and y < 0
            counts["earlier exit"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(93)
    data = Counter()
    profiles(data)
    for radix in (4, 5, 6, 7, 9, 11, 13, 16):
        physical(radix, 3, gen, data)
    print(dict(data))
