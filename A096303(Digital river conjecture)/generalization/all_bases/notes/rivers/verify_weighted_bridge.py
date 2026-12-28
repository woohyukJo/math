"""Algebra and indexing checks for WeightedBridge, including the extra step."""
from collections import Counter
from fractions import Fraction as F
from random import Random

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_third_passage import digit_sum as s


def nu(x, b):
    assert x > 0
    n = 0
    while x % b == 0:
        n, x = n+1, x//b
    return n


def exponents(rng, tally):
    for b in range(11, 400):
        D = b-1
        top = (b+1)//2+8
        r = F(7, 9)
        L = (1-r**b)/(1-r)
        assert L*r**6 < 1 and r**(-2)+r**b < 1+r
        for v in range(2, 8):
            assert 2*(v*top+(v-1)*((D+1)//2+2)) < b**v
        for _ in range(12):
            delta = rng.randint(0, b-5)
            r = F(rng.randint(65, 99), 100)
            L = (1-r**b)/(1-r)
            m = 1/L
            n = (1-r**(delta+2))/(1-r**b)
            assert (m+r**(-delta-2)*n < 1) == (r**(-delta-2)+r**b < 1+r)
            tally["weight condition"] += 1


def signed(b, rng, tally):
    D = b-1
    for _ in range(100):
        h = rng.randrange(8, 24)
        P, Q, R = b**h, b**(h-1), b**(h-2)
        delta = rng.randint(0, b-5)
        c = rng.randint(-b, b)
        C = c+delta
        orbit = rng.randint(c, C)
        q = 3+C-orbit
        assert 2 <= b-q <= b-3
        t = rng.randrange((b-q)*Q)
        assert C+3-s(q*Q+t, b) == orbit-s(t, b)
        j = delta+3
        Y = P-j*Q
        x = rng.randrange(j*Q)
        assert C+2+s(Y+x, b) == c+D+s(x, b)
        assert j*R < Q and (delta+2)*Q+h**3 < P
        for block in (1, 2):
            j = 1 if block == 1 else delta+3
            Y = P-j*Q
            z = rng.randrange(D*h+1)
            w = Y-1-z
            t = rng.randrange(3)
            z1 = Y-1-(w+s(w, b)+C+block-s(t, b))
            assert z1 == z+s(z, b)-D*h+j-C-block+s(t, b)
            assert j*R+1-1 <= (R if block == 1 else Q)
        tally["translated blocks"] += 1
        U = R
        I = 0
        while U > b**2:
            I += b*U
            B = I-U
            assert nu(I, b) == nu(U, b)+1 and nu(B, b) == nu(U, b)
            assert nu(B//U+1, b) == 1
            i = rng.randrange(U)
            assert s(B+i, b)-s(I+i, b) == D-1
            V = U//b
            new_time = I+V+1-V
            assert new_time == I+1 and I % V == 0
            assert new_time-I == 1 and I+V+1 < I+b*V
            assert I*D <= P and I+V+1 < P-Q
            U = V
            tally["clock reductions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, tally = Random(272), Counter()
    exponents(rng, tally)
    for base in range(11, 91):
        signed(base, rng, tally)
    print(dict(tally))
