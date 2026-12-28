"""Outward rounding for the two digit weights in FastDelay."""
from bisect import bisect_right
from fractions import Fraction
from math import exp, expm1, log

U = 10**27


def updiv(n, d):
    return -(-n//d)


def interval_power(x, n):
    a = c = x
    l = h = U
    while n:
        if n % 2:
            l, h = l*a//U, updiv(h*c, U)
        a, c = a*a//U, updiv(c*c, U)
        n //= 2
    return l, h


def propose(b, p, direction):
    lo, hi = 1e-9, 1.0
    for _ in range(56):
        t = (lo+hi)/2
        if log(expm1(-b*t)/expm1(-t)) > p*t:
            lo = t
        else:
            hi = t
    return int(U*(exp(-hi)+direction*1e-11))


class Bound:
    """Enclose V on [0,1] with source weights and target inversion rounded up."""
    def __init__(self, b, r, length):
        assert 0 < r < U
        self.b = b
        self.length = length
        self.M = b**length
        P = 17*b//25
        W = 95*b*b//100
        rb0, rb1 = interval_power(r, b)
        assert (U-rb1)*interval_power(r, P)[0] >= U*(U-r)
        assert (U-rb0)*interval_power(r, W)[1] <= U*(U-r)
        low = [U]
        high = [U]
        for _ in range(b):
            low.append(low[-1]*r//U)
            high.append(updiv(high[-1]*r, U))
        self.prefix = [(U-v)*U//(U-low[-1]) for v in high]
        self.prefix[-1] = U
        self.upper = [updiv((U-v)*U, U-high[-1]) for v in low]
        self.upper[-1] = U
        self.w0 = [v*(U-r)//(U-low[-1]) for v in low]
        self.w1 = [updiv(v*(U-r), U-high[-1]) for v in high]
        assert min(self.w0) > 0
        self.pow = [b**k for k in reversed(range(length))]
        self.charges = {}

    def mass(self, i):
        if i == self.M:
            return U
        assert 0 <= i < self.M
        z = 0
        for _ in self.pow:
            i, d = divmod(i, self.b)
            z = self.upper[d]+updiv(self.w1[d]*z, U)
        return z

    def inverse(self, z):
        y = 0
        for v in self.pow:
            if z >= U:
                return y+v*self.b
            if not z:
                return y
            d = bisect_right(self.prefix, z)-1
            y += d*v
            z = updiv((z-self.prefix[d])*U, self.w0[d])
        return y+int(z > 0)

    def step(self, y, j, lo, hi):
        if (lo, hi) not in self.charges:
            self.charges[lo, hi] = self.upper[hi]-self.prefix[lo]
        gain = updiv(self.w1[j]*self.charges[lo, hi], U)
        return self.inverse(self.mass(y)+gain)


def certificate(b, steps=8, v=6):
    r1 = propose(b, 17*b//25, 1)
    r2 = propose(b, 95*b*b//100, -1)
    first, second = (Bound(b, r, v) for r in (r1, r2))
    M = b**v
    y = updiv(3*M, 10*b)
    unit = updiv(b, steps)
    for j in range(1, b):
        for lo in range(0, b, unit):
            hi = min(lo+unit, b)
            w = min(first.step(y, j, lo, hi), second.step(y, j, lo, hi))
            assert w >= y
            y = w
            if 10*y >= 3*M:
                return None
    return Fraction(3, 10)-Fraction(y, M)


def real_checks():
    F = Fraction

    def exp_up(x):
        assert 0 <= x <= 7
        y = term = F(1)
        for i in range(1, 40):
            term *= x/i
            y += term
        return y+term/4

    def exp_down(x):
        y = term = F(1)
        for i in range(1, 40):
            term *= x/i
            y += term
        return y

    assert exp_up(F(655, 100)*F(68, 100)) < 90
    assert exp_down(F(655, 100)) > 500
    assert F(640*100, 655)*F(499, 500) > 97
    assert 1/exp_down(F(655, 100)*F(63, 1000))+F(1, 97) < 1-1/exp_up(F(655, 100)*(F(174, 1000)-F(1, 640)))
    assert exp_down(F(65, 10)) > 640
    assert exp_down(F(49, 10)) > 128
    assert exp_up(F(11, 1000)) < F(1012, 1000)
    assert exp_up(F(41, 1000)) < F(1042, 1000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    real_checks()
    margins = []
    for b in range(128, 640):
        v = certificate(b)
        assert v, b
        margins.append(v)
    print("bases", len(margins), "smallest slack in millionths", min(margins)*10**6//1)
