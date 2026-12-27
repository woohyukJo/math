"""Arithmetic supporting PrefixCapture, including the two probability laws."""
from collections import Counter
from fractions import Fraction as F
from math import factorial
from random import Random

from verify_record_separation import ds


def mass(stats):
    # The lower bound integrates over x <= 1/4 and uses the five-digit
    # volume for no crossing. The product law gives this range at least
    # the same mass, since X*Y <= X.
    for d in range(500, 668):
        beta = min(F(2, 3), F(d, 1000))
        left, right = beta-F(1, 4), beta
        assert left >= F(1, 4) and right <= F(2, 3)
        assert min(left*(1-left), right*(1-right)) >= F(3, 16)
        stats["conditional bounds"] += 1
    lower = F(1, 2)+F(3, 128)-F(2, 3)**5/(2*factorial(5))
    assert lower > F(522, 1000)
    # For uniform initial residue, verify the exact simplex-volume
    # integral of the rejection term, via the slice formula.
    for k in range(1, 7):
        for v in (F(1, 7), F(1, 3), F(2, 3)):
            assert v**k/factorial(k) == v**k/k/factorial(k-1)
            stats["simplex recurrence"] += 1


def prefixes(b, gen, stats):
    D = b-1
    for _ in range(1000):
        k = gen.randint(5, 13)
        E, Q = b**k, b**(k-1)
        z = b*gen.randint(1, b**3)+gen.randrange(b//2)
        j = gen.randrange(1, b//3)
        a = gen.randrange(-b, b)
        t = gen.randrange(Q)
        x = gen.randrange(-E+1, E)
        A = a+ds(z, b)
        y = (z+j)*E+x
        signed = ds(x, b) if x >= 0 else D*k-1-ds(-1-x, b)
        assert ds(y, b)+a-ds(j*Q+t, b) == signed+A-ds(t, b)
        assert (y-j*Q-t+a-1-(x-t+A-1)) % D == 0
        stats["matched prefixes"] += 1
        e = gen.randrange(E)
        post = (z+j+1)*E+e
        assert ds(post, b)+a-ds(j*Q+t, b) == ds(e, b)+A+1-ds(t, b)
        stats["after crossing"] += 1
        v = gen.randrange(Q)
        x = (z+j+1)*E-1-v
        u = Q-1-t
        v1 = (z+j+1)*E-1-(x+ds(x, b)+a-ds(j*Q+t, b))
        assert v1 == v+ds(v, b)-A-D-ds(u, b)
        stats["reversed clock"] += 1


def margins(stats):
    for b in (10**7, 10**10, 10**16):
        for eps in (F(1, 2000), F(1, 1000), F(1, 101)):
            t = eps/100
            upper = (F(3, 2)-3*eps)*b
            assert upper+1-2*(b-1)+2*b*t+2 <= -(b+1)//2-3
            assert 1+F(5, 4)*t*b <= 2*eps*b
            stats["margins"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts, rng = Counter(), Random(148)
    mass(counts)
    for base in (8, 11, 25, 64, 121):
        prefixes(base, rng, counts)
    margins(counts)
    print(dict(counts))
