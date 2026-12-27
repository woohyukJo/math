"""Finite checks for PowerPlacements, with scaled-down intervals.

They test the signed and physical coordinates and the accumulated errors.
They do not run the asymptotic recipe at its unknown lower cutoff.
"""
from collections import Counter
from math import gcd
from random import Random

from verify_mean_windows import order, nearest
from verify_successive_rows import s


def check_rounding(b, stats):
    # Three short intervals with possible repetition of the bottom one.
    p, w, f, a = 2688, 32, 96, 928
    B = b**7
    D = b-1
    up, down = B+10*p, -B+192
    c = [0, nearest(down, f)]
    for q in range(2, (p-1)//a+1):
        c.append(1-sum((1-D*order(r, b))*c[q//r]
                       for r in range(2, q+1) if q % r == 0))
    for q in range(1, len(c)):
        for j in range(q*a, min(p, q*(a+f)), w):
            val = ref = 0
            for r in range(1, q+1):
                if q % r:
                    continue
                val += D*c[q//r]*sum(order(i+r, b)-order(r, b)
                                      for i in range(j, j+w))
                ref += c[q//r]*(s(j+r-1, b)-s(j+w+r-1, b))
                assert j % w == 0
                stats["scaled cells"] += 1
            assert val == ref+w*(c[1] if q == 1 else 1)
    first = nearest(up, f)
    full = D*first*sum(order(i+1, b) for i in range(p-f, p))
    assert abs(2*(full-up)) <= f+2*abs(first)*abs(s(p-f, b)-s(p, b))
    # Transitivity of dilating a whole cell, with aligned endpoints.
    for i in range(a, p, w):
        for r in range(2, p//i+1):
            for j in range(r*i, min(p, r*(i+w)), w):
                for t in range(1, p//j+1):
                    assert t*r*i <= t*j and t*(j+w) <= t*r*(i+w)
                    stats["nested marks"] += 1


def placement(b, gen, stats):
    D = b-1
    for k in range(2, 15):
        B = b**(7*k//4)
        for _ in range(100):
            r = gen.randrange(-B+1, B)
            if r >= 0:
                cost = 1+s(r, b)
            else:
                cost = D*(7*k//4)-s(-1-r, b)
            assert cost == s(B+r, b)
            stats["positive pivot"] += 1
            # Check lengths without constructing the largest powers.
            p = b**k
            w = b**(k//20)
            f = b**(9*k//10)
            assert p % w == f % w == 0 and f < p
            stats["lengths"] += 1

    # Independent small model of the prefix and the adjacent physical step.
    d0, d = 1, 1+2*D
    U = (b**(d-d0)-1)//D
    L = 3
    for Z in (D, 2*b-2 if b % 2 else b*b-1):
        assert Z % D == 0 and Z % b != 0
        if Z != D:
            # Only a unit is allowed for the stated valuation.
            assert gcd(Z, b) == 1
        v = 4*D
        W = b**L*Z
        height = (W+v-d+1)//D
        assert height*D == W+v-d+1
        # Keep cases with manageable actual powers.
        if height > 1500:
            continue
        X = U*b**height
        for j in (1, 2, b, b**2, 3*b+1):
            for r in (-b**L+1, -1, 0, 1, b**L-1):
                val = j*W+r
                pos = X-1-val
                assert 0 <= val < b**height
                tr = s(j*Z, b)-v
                digit = s(r, b) if r >= 0 else D*(L+order(j, b))-1-s(-1-r, b)
                assert s(val, b) == s(j*Z, b)+digit
                for u in (0, 1, 3):
                    A = 1
                    drift = -A-s(u-1, b) if u else d0
                    add = d0-drift
                    new = r+digit+tr+add
                    assert X-1-(pos+s(pos, b)+drift) == (j-1)*W+new
                    assert (new-2*r-add) % D == 0
                    stats["physical step"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen, totals = Random(111), Counter()
    for base in (4, 5, 6, 7, 10, 14, 21):
        check_rounding(base, totals)
        placement(base, gen, totals)
    print(dict(totals))
