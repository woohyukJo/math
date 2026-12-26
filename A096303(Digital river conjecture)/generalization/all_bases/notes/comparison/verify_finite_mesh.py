"""Small finite checks for FiniteMesh. No lower cutoff on b is claimed."""

from collections import Counter
from fractions import Fraction
from random import Random

from verify_critical_passages import s, odd_part


def projection(b, rng, stats):
    D = b-1
    m = odd_part(D)
    for n in range(2,6):
        S = b**n
        for _ in range(250):
            length = rng.randrange(1,b-1)
            t = rng.randrange(length*S)
            x = rng.randrange(length*S)
            C = (b-length)*S
            assert s(C+x,b)-s(C+t,b) == s(x,b)-s(t,b)
            phase = D//m*rng.randrange(m)
            translated = pow(2,C,D)*phase % D
            assert pow(2,length*S,D)*translated % D == pow(2,b*S,D)*phase % D
            stats["last cells"] += 1
            d = rng.randrange(1,b)
            n0 = d*S//b
            local = rng.randrange(S-n0)
            assert s(n0+local,b) == d+s(local,b)
            stats["time prefixes"] += 1
            u = rng.randrange(S)
            assert s(S-1-u,b) == D*n-s(u,b)
            assert S-1-u+s(S-1-u,b) <= S-1+D*n
            stats["endpoint complements"] += 1


def ratio_steps(stats):
    for k in range(2,16):
        rho = Fraction(1,k)
        delta = rho**6/5
        for p in range(1,9):
            height = Fraction(p,10)
            gain = height*(1+delta)
            assert gain-height == height*delta
            # A fixed loss still wins against a smaller ratio increase.
            assert (1-rho**6/2)*gain+height*rho**6/10 < height
            stats["ratio losses"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    rand = Random(56)
    for base in range(3,34):
        projection(base,rand,tally)
    ratio_steps(tally)
    print(dict(tally))
