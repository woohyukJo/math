"""Proof budgets for the two long-period ranges of BlockEntrance."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_block_spectrum import ROWS, K, PI
from verify_crossing_potential import log_bounds
from verify_digit_profile import first_hits, width_series, activation
from verify_harmonic_entrance import width

T = 26
DATA = ((39, 42, 51, 32, 532, 270, 630, 1170, 2700),
        (45, 35, 43, 33, 544, 200, 360, 830, 1850))


def check(row, data):
    b, _, _, d, _, cap = row
    k, slope, fast, seed, intercept, w, r, h, extra = data
    slope, fast, seed, intercept = map(lambda x: Q(x, 1000),
                                      (slope, fast, seed, intercept))
    w, r, h, extra = map(lambda x: Q(x, 10**6), (w, r, h, extra))
    # Drift penalty.
    assert Q(".5")-d-slope > Q(".42")
    t = Q("1.002")/k
    assert Q(".001")+Q(5*(k+1), 2*isqrt(b))+t*Q(".58")+t*t < slope
    err = Q(1, 3*k)+Q(36, b)
    assert err/(1-err) < fast-slope
    # Separation and first gain.
    x, y = Q(".581")-2*d, Q(".582")+2*d
    lo, hi = x-log_bounds(1+x)[1], y-log_bounds(1+y)[0]
    L = 1+(1-2*d)/y
    assert 1/(L**4-1)+1/(L**3-1) < lo and 1/(L**3-1) < Q(".1")
    assert hi*(1+2*d)/4 < seed and Q(".531408")+2*d < intercept
    assert Q("4.031408")+2*d+Q(".50") < Q("4.60")
    seq, E = width_series(b, seed, 4, negative_intercept=intercept)
    assert E == Q(2620, b) and seq[-1] < w
    assert Q(".0163")-d-4*(r+E+Q(1, b)) > 0
    for level in first_hits(b, 3, depth=21, initial_gain=lambda u, B: min(u, B//2)//6):
        need, _, n = activation(b, level)
        assert Q(need, b)+Q(2, b-1) < r and 2*n < b//10
    # Higher four-digit comparison.
    assert b*h >= 10000 and Q("1.01")*1250/1249 < Q("1.011")
    rate = (Q("1.011")*Q("4.63")/h+800)/b
    rho, g = 4*rate, rate+Q(1221, b)
    assert h+Q(b, b-1)*(rho+g)+Q(1, b) < extra
    assert g < Q(".001") and rho < Q(".003") and 11*rho < b
    assert 16*b**3+1 < 4*b**4 and 705*b < b**5//4
    # Use the same harmonic pair throughout.
    q, j = 500000, 3392
    for a, c in ((8, 9), (9, 16), (16, 32)):
        lower, upper = a*b//8, min(c*b//8, 2**26)
        if lower >= upper:
            continue
        eta = 1/(K*PI)+cap/isqrt(lower)+Q(260, lower)+extra
        assert Q(".031408")+d+eta+Q(10, b) < Q(".175") and eta < Q(".02")
        gap = Q(".5163")-2*d-fast-eta-4*r-Q(10514, b)
        cost = w+r+2*eta+Q(30+3*T*T, b)
        u = next(Q(i, 10) for i in range(290, 340)
                 if gap*Q(i, 10) > log_bounds(1+Q(upper*10, i))[1])
        print("radix bounds, u, harmonic charge in millionths",
              lower, upper, u, -(-u*cost*10**6//1))
        assert q*u <= b and u >= log_bounds(Q(q))[1]+4
        assert u*cost < width(q, j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for row, data in zip(ROWS, DATA, strict=True):
        check(row, data)
