"""Integer checks for the two heights in NestedPlacements.

The very long outer prefix is manipulated by its length and digit sum.
All positions in the smaller block are ordinary integers.
"""
from collections import Counter
from random import Random

from verify_successive_rows import s


def offset(b, z, lead, overshoot, a):
    z -= 1+a+overshoot+s(overshoot, b)+s(lead, b)
    for j in range(lead-1, 0, -1):
        z += s(z, b)-a-s(j-1, b)
    return z


def check(b, order, gen, counts):
    D = b-1
    L, K = b**order, D*order
    Q = L//b
    C, d = 1, 2
    dp = d+(-d+2-C) % D+D
    U = (b**(dp-d)-1)//D
    theta, rem = divmod(L-K-C+1-dp, D)
    assert rem == 0 and theta > 0
    prefix = U*b**theta-4
    Z = prefix*L**2
    assert d+s(prefix, b) == L-K-C-3
    for j in range(4):
        assert d+s(prefix+j, b) == L-K-C-3+j
        counts["inner prefix"] += 1
    A = 2-d
    for _ in range(60):
        i = gen.randint(1, L//2)
        r = (i+Q-1)//Q
        t, y = gen.randrange(L-r*Q), gen.randrange(L-r*Q)
        assert s(r*Q+y, b)-s(r*Q+t, b) == s(y, b)-s(t, b)
        counts["matched prefixes"] += 1
        # Check an actual upper-chart step, allowing a held clock.
        used = gen.choice((0, 1))
        y = L-1 if used else y
        a = Z+(i+1)*L-1-y
        new = y+s(y, b)+C+3-s(i, b)
        hold = int(new >= L)
        assert a+d+s(a, b) == Z+(i+2-hold)*L-1-(new-hold*L)
        counts["hold" if hold else "ordinary"] += 1
        x = gen.randint(L//5, L//2)
        H = (Z+i*L+x)//D
        z = H*D
        assert 0 <= i*L+x-(z-Z) < D
        assert (1-z-A+1-d) % D == 0
        lead = gen.randint(1, 4)
        w = gen.randint(0, D)
        final = offset(b, z, lead, w, A)
        assert (final+d-2**lead*(1-A-lead-w)) % D == 0
        assert abs(final-z-(lead-1)*L) <= (K+4*D+d+6)*lead
        counts["lead shift"] += 1
    # Use a smaller height for the actual outer inputs below the cut.
    for h in range(5, 15):
        P = b**h
        for lead in range(1, 6):
            for w in range(D):
                z = P*P-lead*P-1-w
                steps = 0
                while z < P*P:
                    z += s(z, b)+P-D*h-A
                    steps += 1
                assert steps == lead
                assert z-P*P == offset(b, D*h, lead, w, A)
                counts["outer exit"] += 1


def intervals(b, stats):
    D = b-1
    L = b**4
    lo, hi = L**2//20, 3*L**2//40
    values = [v for v in range(lo, hi) if v % D == 0]
    kept = [v for v in values if L//20 <= v % L <= 33*L//40]
    full = (hi//L-(lo+L-1)//L)
    assert len(kept) >= full*(31*L//(40*D)-2)
    stats["eligible heights"] += len(kept)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, totals = Random(111), Counter()
    for base, depth in ((4, 5), (5, 4), (6, 4), (8, 4), (10, 3), (13, 3)):
        check(base, depth, rng, totals)
        if base < 10:
            intervals(base, totals)
    print(dict(totals))
