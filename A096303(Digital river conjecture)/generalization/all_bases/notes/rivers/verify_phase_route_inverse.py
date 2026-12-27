"""Finite arithmetic checks for PhaseRouteInverse.

All asymptotic conclusions in the note use proofs independently of this file.
"""

from collections import Counter
from random import Random

from verify_exit_stream import digit_sum as s


def inverse(w, C, b):
    """Solve u + floor((u+C)/b) = w, including negative arguments."""
    q, r = divmod(w+C, b+1)
    if r == b:
        u = q*b-C+b
        assert u-1+(u-1+C)//b == w-1
        assert u+(u+C)//b == w+1
        return None
    u = w-q
    assert u+(u+C)//b == w
    return u


def check_rule(b, rng, counts):
    D = b-1
    odd = D
    while odd % 2 == 0:
        odd //= 2
    if odd == 1:
        return
    P = b**9
    for _ in range(300):
        t = rng.randrange(2, 4*b+1)
        tau = rng.randrange(1, P//2)
        A = rng.randint(-(b//5), b//5)
        R = A+s(tau, b)-1
        d = rng.randrange(1, odd)*(D//odd)
        z = rng.randrange(1, b-2)*D+(R+t-1-d) % D
        c = (z-R-t+1+d)//D
        u = t-1-c
        gamma = (s(tau, b)+t-1-s(tau+t-1, b))//D
        pos = P-1-z
        clock = P-tau-t
        prev = P-1-(pos+s(pos, b)+A-s(clock, b))
        assert prev == z+s(z, b)-R-t+D*gamma
        prev_c, rem = divmod(prev-R-t+2+(2*d % D), D)
        assert rem == 0
        prev_u = t-2-prev_c
        assert inverse(prev_u+1+gamma-2*d//D, R-d, b) == u
        counts["complement and phase"] += 1


def low_cycle(ell, M, counts):
    D = M*(2**ell-1)
    b = D+1
    R = D-M
    phases = [D-2**j*M for j in range(ell)]
    for j, d in enumerate(phases):
        assert 2*d % D == phases[(j+1) % ell]
    # At the first carry the vector of counts depends only on n.
    for n in range(1, b+1, max(1, b//23)):
        us = [(n-1+j)//ell for j in range(ell)]
        for _ in range(b):
            new = [inverse(us[(j+1) % ell]+2-2*d//D, R-d, b)
                   for j, d in enumerate(phases)]
            if None in new:
                j = new.index(None)
                assert j in (ell-1, ell-2)
                counts["first or second missing digit"] += 1
                break
            us = new
        else:
            raise AssertionError((ell, M, n))


def pattern(M, x, y, first, counts):
    b = 3*M+1
    for delta in ([2] if first else [3, 4]):
        for _ in range(b):
            xx, yy = inverse(y+delta, M, b), inverse(x+delta-1, 0, b)
            if xx is None or yy is None:
                counts["ordered pair obstruction"] += 1
                return
            assert xx >= y+1 and yy >= x+1
            x, y = xx, yy
    raise AssertionError((M, x, y, first))


def all_patterns(M, counts):
    b, L = 3*M+1, 2*M+1
    for first in (True, False):
        for x in range(L):
            for y in (x, x-1):
                if y >= (0 if first else b//2-1):
                    pattern(M, x, y, first, counts)


def first_inputs(M, counts):
    D, b = 3*M, 3*M+1
    for R in range(2*D):
        data = []
        for phase in (M, 2*M):
            z = (R-phase) % D
            data.append({u for u in range(z, R+1, D) if u+s(u, b) <= R})
        if not all(data):
            continue
        if R == 2*M:
            assert data == [{M}, {0}]
        elif R == 4*M:
            assert data == [{0}, {2*M}]
        else:
            r = R-5*M
            assert 0 <= r < M
            if r:
                assert data == [{M+r}, {r, 3*M+r}]
            else:
                assert data == [{M, 4*M}, {0}]
        counts["first input pair"] += 1


def direct_reverse(M, counts):
    """Use F itself and all inverse branches in the forbidden range."""
    D, b = 3*M, 3*M+1
    for r in range(M//2-1):
        R = 5*M+r
        for n in range(1, 2*r+3):
            for upper in (0, b-2, b-1):
                last = b-n+b*upper
                rows = [set() for _ in range(2)]
                for z in range(R+1):
                    if z+s(z, b) > R:
                        continue
                    d = (R-z) % D
                    if d in (M, 2*M):
                        rows[d//M-1].add(z)
                for t in range(2, 4*b+1):
                    cost = R+1+s(last+t-1, b)-s(last, b)
                    new = [set(), set()]
                    for i, phase in enumerate((M, 2*M)):
                        for z in rows[1-i]:
                            rhs = z+cost
                            assert rhs < b*b
                            # On this range s(z') is at most 2D.
                            root = rhs-(rhs-R-t+1+phase) % D
                            for u in range(root, max(-1, rhs-2*D-1), -D):
                                if u+s(u, b) == rhs:
                                    new[i].add(u)
                    if not all(new):
                        counts["actual inverse failure"] += 1
                        break
                    rows = new
                else:
                    raise AssertionError((M, r, n, last))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    stats = Counter()
    random = Random(46)
    for base in range(6, 81):
        check_rule(base, random, stats)
    for period in range(2, 8):
        low_cycle(period, 17, stats)
    for period in range(8, 11):
        low_cycle(period, 1, stats)
    for scale in (19, 20, 25, 30, 31, 72, 73, 126):
        first_inputs(scale, stats)
        all_patterns(scale, stats)
    for scale in (19, 20, 25, 30, 31):
        direct_reverse(scale, stats)
    print(dict(stats))
