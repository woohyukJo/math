"""Digit and counting identities in NormalizedRuns and ConstantExcess."""
from collections import Counter
from random import Random

from verify_split_rows import digits


def depth_shifts(b, rng, counts):
    D = b-1
    h = 6
    P, Q = b**h, b**(h-1)
    for _ in range(500):
        v = rng.randrange(1, max(2, b//10))
        A = rng.randint(-b//6, b//7)
        j = rng.randrange(4, 4+b//10)
        l = rng.randrange(3, 4+b//10)
        q = j-1+v
        a = A+j-1
        c = A-v
        i = rng.randrange(q*Q)
        x = rng.randrange(l*Q, P)
        z = x-l*Q
        assert x+j*Q == z+(j+l)*Q
        assert (x-i+a-1-(z-i+a+l-1)) % D == 0
        upper = x+digits(x, b)+a-digits(i, b)
        lower = z+digits(z, b)+a+l-digits(i, b)
        assert upper-lower == l*Q
        counts["common depth"] += 1
        pivot = (b-l-1)*Q
        y = rng.randrange((l+1)*Q)
        t = rng.randrange(Q)
        moved = y+pivot+digits(y+pivot, b)+a+l-digits(q*Q+t, b)
        assert moved-pivot == y+digits(y, b)+c+D-digits(t, b)
        assert (l+1)*(Q//b)+1 < Q
        counts["earlier clock"] += 1
        for k in (1, 2):
            d = b-j-v+k
            w = rng.randrange(d*Q)
            deficit = d*Q-1-w
            assert w+j*Q == (b-v+k)*Q-1-deficit
            idx = rng.randrange(2, d)
            assert deficit == (d-idx)*Q-1-(w-(idx-1)*Q)+Q
            counts["relative deficit"] += 1


def chains(b, rng, counts):
    for _ in range(3000):
        K = rng.randrange(40, b//2)
        J = rng.randrange(20, K)
        length = rng.randrange((J+1)//2-2, 3*b)
        top = min(b, J+length+3)
        assert K*top <= 7*b*min(length-1, K)
        lo = max(1, b-J-(length+2)+1)
        hi = b-((J+1)//2)+1
        assert hi-lo+1 <= top
        counts["length bounds"] += 1
        if b <= 300 and length < 80:
            union = {d-a+1 for d in range(b-J, b+1)
                     for a in range((J+1)//2, min(d, length+2)+1)}
            assert len(union) <= top
            counts["enumerated unions"] += 1


def placement(b, rng, counts):
    for _ in range(50):
        C = rng.randint(-b//6, b//8)
        length = rng.randrange(b//80, b//40)
        h = rng.randrange(5, 9)
        P = b**h
        H = (b-1)*h
        for A in (78*b//100, 79*b//100, 80*b//100):
            q = C+b-2-A
            d = P-H-A-1
            assert q >= 1 and b-q-1-length >= 2
            assert P-H-d-digits(b, b) == A
            for j in (-q, 0, 1, length):
                prefix = b-q-1-j
                assert P-H-d-digits(prefix, b) == C+j
                counts["blocks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    random = Random(84)
    stats = Counter()
    for base in range(20, 80):
        depth_shifts(base, random, stats)
    for base in (120, 250, 10**5, 10**20):
        chains(base, random, stats)
        placement(base, random, stats)
    print(dict(stats))
