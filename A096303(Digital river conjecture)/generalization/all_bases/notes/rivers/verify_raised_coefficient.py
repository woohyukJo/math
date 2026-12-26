"""Finite identities for RaisedCoefficient.

No large-base cutoff or terminal condition is inferred by these tests.
"""

from collections import Counter
from random import Random

from verify_single_drift import digits as s


def counts_at_launch(b, tally):
    D = b-1
    step = (D-1).bit_length()+1
    # Test all nonzero members of the stable subgroup.
    for x in range(D & -D, D, D & -D):
        r = x
        for t in range(step):
            if 2*r <= D:
                break
            v = 2*r % D
            assert D-v == 2*(D-r)
            r = v
        assert 2*r <= D
        for i0 in (0, 1, 2):
            i = i0+t
            assert i+b//5+r < D
            # Least height in the residue. All larger ones add D.
            for cost in (-b//5-3, 0, b//5):
                x0 = (i+cost+r) % D
                assert (x0-i-cost-r)//D >= 0
                assert 2*b-i-cost-r > 0
                tally["launch counts"] += 1
    assert (step+3)**2 <= b
    M = b+(1-b//5)+2-((b+1)//2)-8
    if b >= 200:
        assert M > b//5
        assert 1-b//5+2+b-M >= (b+1)//2+8


def check_clock(b, rng, tally):
    D, h = b-1, 5
    P, H = b**h, D*h
    Q, R = P//b, P//(b*b)
    for _ in range(500):
        C = 1-rng.randint(-b//5, b//5)
        a = rng.randrange(1, b-1)
        t = rng.randrange(P-a*Q)
        assert s(b, a*Q+t) == a+s(b, t)
        if t+1 < P-a*Q:
            assert s(b, a*Q+t+1) == a+s(b, t+1)
        x = rng.randrange(P)
        assert x+s(b, x)+C+a-s(b, a*Q+t) == x+s(b, x)+C-s(b, t)
        z = rng.randrange(2*H)
        w = P-1-z
        W = w+s(b, w)+C
        y = z+s(b, z)-H-C
        assert P-1-W == y
        if W >= P:
            assert W-P == -1-y
        tally["translated clocks"] += 1
        # Test the state and clock prefix of the accelerated launch.
        q = rng.randrange(1, D)
        v = rng.randrange(q*Q)
        j = rng.randrange(R)
        assert s(b, P-q*Q+v) == b-q+s(b, v)
        gain = s(b, P-q*Q+v)+C+2-s(b, j)
        assert gain == s(b, v)+C+2+b-q-s(b, j)
        u = rng.randrange(P-R)
        cost = (s(b, u)+1-s(b, u+R))
        assert cost >= 0 and cost % D == 0
        assert C+1-s(b, u+R) == C-s(b, u)+cost
        tally["pivot and shortened clock"] += 1
        # The signed rule is a physical step on the last row chart.
        i = rng.randrange(P-1)
        x = rng.randrange(-H, P)
        j = rng.randrange(4)
        c = C+j
        X = (i+1)*P-1-x
        if x < 0:
            W = x+H+c-s(b, i+1)-s(b, -1-x)
        else:
            W = x+s(b, x)+c-s(b, i)
        Y = X+s(b, X)+P-H-c
        assert Y == (i+2)*P-1-W
        assert (W-(i+1)+c-1-2*(x-i+c-1)) % D == 0
        if W >= P:
            assert Y == (i+1)*P-1-(W-P)
        tally["signed physical steps"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    rand = Random(400)
    for base in range(200, 521):
        counts_at_launch(base, stats)
    for base in range(6, 44):
        check_clock(base, rand, stats)
    print(dict(stats))
