"""Shorter cells, coefficient shifts and timing in SuccessiveRows."""

from collections import Counter
from random import Random


def s(x, b):
    assert x >= 0
    v = 0
    while x:
        x, q = divmod(x, b)
        v += q
    return v


def local(b, rng, tally):
    P = b**6
    Q = P//b
    R = Q//b
    D = b-1
    for _ in range(240):
        a = rng.randrange(b//2, 3*b//2+1)
        j = rng.randrange(1, b)
        y = rng.randrange(P-j*Q)
        t = rng.randrange(Q)
        assert s(j*Q+y, b)+a-s(t, b) == s(y, b)+a+j-s(t, b)
        assert (j*Q+y-t+a-1-y+t-a-j+1) % D == 0
        tally["initial pivots"] += 1

        step = rng.randrange(1, b)
        r = rng.randrange((j+step-1)//step)
        p = b-j+r*step
        t = rng.randrange(min(step, b-p)*R)
        x = rng.randrange(Q)
        assert s(r*Q+x, b)+a-s(p*R+t, b) == s(x, b)+a+r-p-s(t, b)
        assert (r*Q+x-(p*R+t)+a-1-x+t-a-r+p+1) % D == 0
        assert a+r-p <= a+r-b+j
        tally["post-hit groups"] += 1

        l = rng.randint(3, b-1)
        t = rng.randrange(l*Q)
        p, i = divmod(t, Q)
        assert s(t+1, b) == p+s(i+1, b)
        row = rng.randint(0, Q//3)
        lead = rng.randrange(1, Q//3+1)
        actual = (l*Q-lead)-(row-1)+(l-1)
        assert actual+lead == l*(Q+1)-row
        tally["timing"] += 1


def counts(tally):
    for b in range(5, 750):
        for T in (2, 3, 4, 5, 10, 32):
            j = b-1
            rounds = 0
            power = 1
            while j > T:
                j = (j+T-1)//T
                rounds += 1
                power *= T
                assert j == (b-1+power-1)//power
            assert j <= T and power < b
            tally["integer reductions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    rand = Random(65)
    for base in range(5, 96):
        local(base, rand, stats)
    counts(stats)
    print(dict(stats))
