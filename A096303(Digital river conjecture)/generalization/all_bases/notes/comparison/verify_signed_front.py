"""Checks of SignedFront and FrontRows; asymptotic cutoffs are not enumerated."""

from collections import Counter
from random import Random

from verify_rotation_step import digits, signed


def short_word(b, rng, counts):
    D = b-1
    # Test the floor inequality from the last half of a word below the split.
    for _ in range(400):
        k = rng.randint(3, 15)
        Y = b**k
        i = Y-rng.randint(1, b//2)
        n = rng.randint(-(b//4), 15)
        a = rng.randint(1, b//2-20)
        phase = rng.randrange(1, D)
        high = 2*phase//D
        x = b*i+b-a+phase+D*n
        y = x+digits(x, b)+a-digits(i, b)
        m, rem = divmod(y-b*(i+1)-b+a-2*phase % D, D)
        q = x//b
        assert rem == 0 and q >= Y-b
        assert m <= n and (m < n if high == 0 and phase >= a+15 else True)
        counts["last half"] += 1


def signed_prefixes(b, rng, counts):
    D = b-1
    n = 10
    S = b**n
    P = S*b
    for _ in range(100):
        a = rng.randint(1, b)
        j = rng.randrange(1, b)
        z = rng.randrange(-S, S)
        v = rng.randrange(S//b)
        t = j*(S//b)+v
        X = j*S+z
        Y = X+digits(X, b)+a-digits(t, b)
        assert Y-j*S == z+signed(z, n, b)+a-digits(v, b)
        counts["signed orders"] += 1
        U = b**rng.randrange(n-1)
        i = rng.randint(U, S-1)
        # Extra terms after a clock shift on the two signs.
        for inc in (0, 1):
            extra = 1+inc+digits(i-U, b)-digits(i+inc, b)
            assert extra >= 0 and extra % D == 0
            counts["clock payments"] += 1
        y = P-rng.randint(1, b)
        d = P-D*(n+1)-a
        x = (S+1)*P-1-y
        actual = x+digits(x, b)+d
        raw = y+digits(y, b)+a-1
        assert raw >= P and actual == (S+1)*P-1-(raw-P)
        counts["extra step"] += 1
        # The two high digits are both removed after the late reset.
        m = rng.randrange(b)
        i = S-S//b+m*(S//b**2)+rng.randrange(S//b**2)
        assert digits(i, b) == D+m+digits(i % (S//b**2), b)
        counts["late prefixes"] += 1


def folds(b, rng, counts):
    D = b-1
    for _ in range(100):
        z = D*rng.randint(1, 12)
        k, rem = divmod(z+1+digits(z-1, b), D)
        assert rem == 0 and b**k > z
        v = rng.randrange(1, 5*b)
        x = v*b**(k+1)+b**k-z
        assert x+digits(x, b) == x+z+digits(x+z, b)
        counts["folds"] += 1


def rounds(b, counts):
    for den in (25, 100, 1400):
        j = max(1, b//(400*den)+1)
        steps = 0
        while j > 1:
            groups = (j+3)//4
            for i in {0, groups-1}:
                assert b-j+4*i in range(b)
                assert b-j+4*i+min(j-4*i, 4) <= b
                assert i+j <= b//den
                counts["short groups"] += 1
            j = groups
            steps += 1
        assert steps <= b.bit_length()+1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    random = Random(75)
    stats = Counter()
    for base in range(60, 201):
        short_word(base, random, stats)
        signed_prefixes(base, random, stats)
        folds(base, random, stats)
    for size in (10**6, 10**10, 10**20, 2**500):
        rounds(size, stats)
    print(dict(stats))
