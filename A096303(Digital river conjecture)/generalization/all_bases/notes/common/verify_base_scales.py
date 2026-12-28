"""Rational bounds on individual scale choices, not a sufficient base cutoff."""

from fractions import Fraction as F


def atanh_series(x):
    assert 0 <= x <= F(1, 3)
    n = 36
    low = 2*sum(x**(2*k+1)/(2*k+1) for k in range(n))
    high = low+2*x**(2*n+1)/((2*n+1)*(1-x*x))
    return low, high


def rd(x):
    return F(x*10**28//1, 10**28)


def ru(x):
    return -rd(-x)


def log_range(x):
    assert x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    a, b = atanh_series(F(1, 3))
    l, h = atanh_series((x-1)/(x+1))
    return rd(k*a+l), ru(k*b+h)


def root_floor(x):
    n = x*10**60//1
    low, high = 0, 1
    while high**3 <= n:
        high *= 2
    while high-low > 1:
        mid = (high+low)//2
        if mid**3 <= n:
            low = mid
        else:
            high = mid
    return F(low, 10**20)


def estimates(digits, allowance=4):
    # Here b = 10**digits. Use only logarithms of the displayed parameters.
    ln10, ln10up = log_range(F(10))
    ln2, ln2up = log_range(F(2))
    L, H = digits*ln10, digits*ln10up
    l, h = log_range(L)[0], log_range(H)[1]
    w = root_floor(L/h)
    wup = root_floor(H/l)+F(1, 10**20)
    order = 10-((-w)//2)
    assert order == 10-((-wup)//2)
    beta = F(1, 4)-F(order-2, 5)/w
    beta_up = F(1, 4)-F(order-2, 5)/wup
    s0, s1 = 1/(1000*wup), 1/(1000*w)
    low = ln2+150*(1-3*s1)*l-(allowance-3)*s1*H
    high = ln2up+150*(1-3*s0)*h-(allowance-3)*s0*L
    ratios = [v/a for v in (low, high) for a in (ln10, ln10up)]
    return order, beta, beta_up, min(ratios), max(ratios)


def show(bag):
    return tuple(float(x) for x in bag)


if __name__ == "__main__":
    assert 200000101*10 == 2_000_001_010
    for e in (1_290_000, 1_293_550, 1_293_551, 500_000_000, 527_948_361, 527_948_362):
        h, low, high, left, right = estimates(e)
        assert high-low < F(1, 10**15) and right-left < F(1, 10**15)
        if e == 1_290_000:
            assert h == 40 and F(1198888, 10**7) < low <= high < F(1198889, 10**7)
        if e == 1_293_550:
            assert high < F(12, 100)
        if e == 1_293_551:
            assert low > F(12, 100)
        if e == 500_000_000:
            assert F(4613, 100) < left <= right < F(4614, 100)
        if e == 527_948_361:
            assert left > 0
        if e == 527_948_362:
            assert right < 0
        print("log10(b)", e, "h", h, "uncut exponent and log10 ratio", show([low, left]))

    for e, sign in [(2_800_000, 1), (3_000_000, -1)]:
        left, right = estimates(e, allowance=30)[-2:]
        print("adjusted log10(b)", e, "log10 ratio", show([left, right]))
        assert (left > 0 if sign > 0 else right < -39)
