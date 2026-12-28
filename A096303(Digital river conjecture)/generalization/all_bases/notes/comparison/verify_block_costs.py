"""Exact costs of blocks of b inputs for the lower bound in BlockCosts."""
from bisect import bisect_right
from fractions import Fraction as F


def test(b):
    D, top = b-1, b**4
    bit = D & -D
    r = F(5*b, 5*b+7)
    L = (1-r**b)/(1-r)
    lo, hi = -6*b, 4*D+2
    assert r**(-b) > F(18, 5) and r**(-D) < 5
    assert r**lo > (1+F(hi-lo, D))*r**(-3*D)
    assert (1/r-1)*(D+hi-lo) > 1
    # At k=4 the very expensive jump bound is strict. It propagates
    # as either k or the integer excess over (k+4)b increases.
    assert r**(-8*b) > 2*(1+4+F(2+8*b, D))*r**(-4*D)
    u, v = r.numerator, r.denominator
    scale = u**(-lo)*v**hi
    charges = [u**(h-lo)*v**(hi-h) for h in range(lo, hi+1)]
    digits = [0]*top
    for x in range(1, top):
        digits[x] = digits[x//b]+x % b
    choices = [[(h, charges[h-lo]) for h in range(hi, lo-1, -1)
                if (d+1-h) % D and not (d+1-h) % bit] for d in range(D)]
    costs = [(top+1)*scale*125]*top
    costs[0] = 0
    for x in range(top-1):
        # All edges go strictly to the right. Each allowed end covers
        # every smaller end after x. The costs stay nondecreasing.
        last = x
        for h, charge in choices[x % D]:
            z = x
            best = x
            for t in range(b):
                z += digits[z]+2-h-t
                if z < 0:
                    break
                if z >= top-1:
                    best = top-1
                    break
                if z > best:
                    best = z
            if best <= last:
                continue
            new = costs[x]+charge
            if costs[best] > new:
                left = bisect_right(costs, new, last+1, best+1)
                costs[left:best+1] = [new]*(best-left+1)
            last = best
            if last == top-1:
                break
    assert costs[-1] < (top+1)*scale*125
    assert all(costs[i+1] >= costs[i] for i in range(top-1))
    lower = F(costs[-1], scale)/L**2
    for k in range(4, 13):
        H = b*(D*k+2+b*(k+4))
        assert H < top
        lower -= (L-1)*F(costs[H], scale)/L**(k-1)
    lower -= r**(-3*D)*(3*13+8+3/(L-1))/L**11
    assert lower > F(23, 20)
    return lower


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for b in range(11, 17):
        value = test(b)
        print(b, "lower cost in millionths", int(value*10**6), flush=True)
