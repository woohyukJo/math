"""Enclose the Lebesgue-measure threshold in CubeThreshold.md.

Only integers and rational numbers enter the certificate. The small
ordinary decimals printed at the end are outward-rounded displays.
"""
from fractions import Fraction as F
from functools import lru_cache

Q = 10 ** 36
N = 94


def ex(t):
    """Lower bound for Q * exp(t/Q), error less than 200."""
    assert 0 <= t <= Q
    term = value = Q
    for i in range(1, 49):
        term = (term * t) // (Q * i)
        value += term
        if not term:
            break
    return value


E = ex(Q)


class Lift:
    def __init__(self, a):
        assert 3 * Q <= 100 * a <= 9 * Q or 95 * Q <= 100 * a <= 104 * Q
        self.reflect = a > Q // 2
        self.u = u = a - Q // 2 if self.reflect else a + Q // 2
        self.s = Q - u
        self.es = ex(Q - u)
        self.cap = ex(u) - Q - u if self.reflect else 0

    def point(self, X):
        """Enclose the increasing lift at the exact point X/Q."""
        q, x = divmod(X, Q)
        u, c, rev = self.u, self.cap, self.reflect
        sign = 1 if rev else -1
        v = x + sign * u
        h = Q + sign * u
        # Free endpoint, the exponential solution before clamping.
        y = (v * E) // Q - sign * Q - sign * u
        base = min(Q, max(c, y))
        shift = q * Q + base
        # Below the top crossing or on the flat part after it.
        if y < Q - 500:
            return shift - 500, shift + 500
        test = (v * self.es) // Q - h - sign * self.s
        if (not rev and test < -500) or (rev and test > 500):
            value = shift + c
            return value - 1000, value + 1000

        # Invert the level-one hit time. Newton steps only propose t.
        # The last residual certifies its distance from the clipped root.
        t = 0
        for _ in range(12):
            diff = h + sign * t - (v * ex(t)) // Q
            if abs(diff) <= 1000:
                break
            denom = h + sign * (t - Q)
            t = max(0, min(Q, t + (diff * Q) // denom))
        diff = h + sign * t - (v * ex(t)) // Q
        radius = 10 * (abs(diff) + 500)
        z = max(self.s, t) if rev else min(self.s, t)
        val = ((u + z) * ex(Q - z)) // Q - Q - u
        value = shift + max(0, sign * val)
        err = 1500 + 3 * radius
        return value - err, value + err

    def bound(self):
        # If an iterate sends this interval into itself plus n, the
        # rotation number is exactly n divided by the iterate count.
        left = self.cap - 10 ** 9
        right = self.cap + 10 ** 9
        lo, hi = left, right
        lower, upper = F(-2), F(2)
        history = [(lo, hi)]
        for k in range(1, N + 1):
            lo, hi = self.point(lo)[0], self.point(hi)[1]
            assert lo <= hi
            n = (lo - left) // Q
            if hi <= right + n * Q:
                lower = upper = F(n, k)
                break
            for j, (low, high) in enumerate(history):
                den = k - j
                num = (lo - high) // Q
                if num * lower.denominator > lower.numerator * den:
                    lower = F(num, den)
                num = -((low - hi) // Q)
                if num * upper.denominator < upper.numerator * den:
                    upper = F(num, den)
            assert lower <= upper
            if hi - lo > Q:
                break
            history.append((lo, hi))
            if upper == lower:
                break
        if self.reflect:
            return -upper, -lower
        return lower, upper


@lru_cache(maxsize=None)
def excess(a):
    lower, upper = Lift(a).bound()
    assert upper < 1
    return lower / (1 - lower), upper / (1 - upper)


def integrate(a, b, depth):
    lo = excess(b)[0]
    hi = excess(a)[1]
    assert lo <= hi
    if lo == hi or not depth:
        return lo * (b - a) / Q, hi * (b - a) / Q
    m = (a + b) // 2
    l, h = integrate(a, m, depth - 1)
    x, y = integrate(m, b, depth - 1)
    return l + x, h + y


def bounds(depth):
    # The middle interval contributes exactly zero by monotonicity.
    a = 314 * Q // 10000
    b = 315 * Q // 10000
    x, y = 9 * Q // 100, 95 * Q // 100
    assert excess(x) == excess(y) == (0, 0)
    positive = integrate(a, x, depth)
    negative = integrate(y, Q + a, depth)
    lo, hi = (sum(z) for z in zip(positive, negative))
    # The endpoint intervals have constant rotation.
    assert excess(a) == excess(b) and excess(a + Q) == excess(b + Q)
    assert excess(a) == (F(2, 5),) * 2
    assert excess(a + Q) == (-F(1, 4),) * 2
    p_low = F(a, Q) + lo * F(20, 13)
    p_high = F(a, Q) + hi * F(20, 13)
    assert F(a, Q) < p_low <= p_high < F(b, Q)
    # The descent area is also the area of the positive lobe from
    # the root up to the zero plateau. Subtracting yields q_2 - 1.
    left_low = p_low - positive[1] + (p_low - F(a, Q)) * F(2, 5)
    left_high = p_high - positive[0] + (p_high - F(a, Q)) * F(2, 5)
    assert F(16300, 10**6) < left_low <= left_high < p_low
    print("Left endpoint bounds in billionths",
          left_low * 10**9 // 1, -((-left_high * 10**9) // 1), flush=True)
    return p_low, p_high


def show(depth):
    lo, hi = bounds(depth)
    print("depth", depth, "grid points", excess.cache_info().currsize,
          "bounds in billionths", lo * 10**9 // 1, -((-hi * 10**9) // 1), flush=True)
    return lo, hi


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    lo, hi = show(15)
    assert F(31400, 10**6) < lo <= hi < F(31408, 10**6)
