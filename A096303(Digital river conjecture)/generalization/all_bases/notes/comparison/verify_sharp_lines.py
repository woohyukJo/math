"""Rational short-range certificate for SharpLines, and local arithmetic checks."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, factorial
from random import Random

from verify_third_passage import digit_sum as s


def small_cost(b):
    """Crossing with cost 2^(length - digit sum of input) at coefficient zero."""
    D, L = b-1, 2*(1-F(1, 2**b))
    h = 11
    n = b**h
    span = 3*D*h+10
    # Common denominator 2^(D*h). A path through all units costs at most 2*n.
    unit = 1 << (D*h)
    assert 2**(span-D*h) > 2*n
    costs = [0]
    weights = [0]*n
    for y in range(1, n):
        weights[y] = weights[y//b]+y % b
        best = min(costs[y-d]+(unit << d)//(1 << weights[y-d])
                   for d in range(1, min(y, span)+1))
        assert best <= 2*y*unit
        costs.append(best)
    # k >= h gives loss at most 2*D*k at each joining scale.
    lower = F(costs[-1], unit)/L**(h-1)-2*D*(h+1/(L-1))/L**(h-1)
    return lower


def tail_poly(x, start):
    return x**start*(start**2/(1-x)+2*start*x/(1-x)**2
                     +x*(1+x)/(1-x)**3)


def exp_lower(x):
    # Alternating Taylor through degree 15 at -x, 0 <= x <= 1.
    assert 0 <= x <= 1
    term = total = F(1)
    for i in range(1, 16):
        term *= -F(x, i)
        total += term
    return total


def check_penalties(b, v):
    B = b**v
    D = b-1
    c = F(29, 20)
    # Outward integer rounding on a common denominator.
    H = 10**10
    assert B >= 4 and H < B**16*factorial(16)
    low = int(H*exp_lower(F(1, B)))
    r = F(low, H)
    R = F(low+2, H)
    L = (1-r**b)/(1-r)
    ell = F(int(L*H), H)
    e0 = F(2718281, 10**6)
    assert sum(F(1, factorial(i)) for i in range(12)) >= e0
    total = F(0)
    N = 44
    # Use monotonicity in r separately for each positive or negative term.
    down, up = [H], [H]
    for _ in range(D*N):
        down.append(down[-1]*low//H)
        up.append((up[-1]*(low+2)+H-1)//H)
    for k in range(1, N):
        z = F(down[D*k-1], H)
        beta = (min(c, 1/z if z else c)-1)**2/2
        penalty = F(up[D*k], H)*beta
        for u in range(k):
            penalty += max(0, F(up[s(u, b)], H)-c*e0**u*z)
        total += F(ceil(H*penalty), H)/ell**k
    x = 1/ell
    # For k >= N the summand is bounded by (1+k)/L^k.
    total += x**N*((1+N)/(1-x)+x/(1-x)**2)
    gap = B*(1-R-total)
    assert gap > 0, (b, v, float(gap))
    return gap


def row_checks(b, rng, counts):
    D = b-1
    for _ in range(150):
        v = rng.randrange(1, 9)
        B = b**v
        k = rng.randrange(1, 12)
        j = rng.randrange(1, b)*b**k
        u = rng.randrange(min(b**k, k+1))
        h = u+1+rng.randrange(min(b**k-u, 10))
        assert s(j+u-h, b)-s(j+u, b) <= k*D-1-s(u, b)
        q = rng.randrange(b**6)
        d = rng.randrange(10)
        a, z = rng.randrange(B), rng.randrange(B)
        x = (q+1)*B-1-a
        y = (q+d+1)*B-1-z
        assert s(x, b) == s(q, b)+v*D-s(a, b)
        assert y-x == d*B+a-z
        assert s(q+1, b) <= s(q, b)+1
        c = B-v*D
        t = rng.randrange(b**12)
        x0 = t*B+B-1
        assert x0+s(x0, b)+c-s(t, b) == x0+B
        counts["row identities"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for b in (2, 3):
        z = small_cost(b)
        print("first slope", b, "lower cost in thousandths", int(z*1000))
        assert z > 1
    cases = [(b, 1) for b in range(4, 64)]
    cases += [(b, v) for b in range(2, 6) for v in range(2, 10) if b**v < 256]
    low, case = min((check_penalties(b, v), (b, v)) for b, v in cases)
    print(len(cases), "bounds, minimum scaled margin in millionths",
          int(low*10**6), "at", case)
    assert F(53, 50)*F(42, 125)+tail_poly(F(2, 11), 3)*F(11, 2) < F(4, 5)
    assert F(53, 50)*F(16*6, 256)+4*tail_poly(F(51, 100), 22) < F(1, 2)
    rng, counts = Random(275), Counter()
    for base in range(2, 84):
        row_checks(base, rng, counts)
    print(dict(counts))
