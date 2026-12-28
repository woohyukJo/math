"""Boundary conventions, shortened cells and exponents for ThirdMargin."""
from fractions import Fraction as Q
from math import ceil, floor
from random import Random


def groups(b, N, x, y):
    # Time measured in units of one lower-order period.
    left, right = ceil(x), floor(y)
    if left > right:
        assert y-x < 1
        return
    n = right-left
    assert y-x-n < 2
    count, remainder = divmod(n, N)
    assert count+int(remainder > 0) <= Q(b, N)+1
    assert n == count*N+remainder
    assert 0 <= remainder < N


def test_argument(y, w, tau, sign):
    rho = tau/4
    x = y-sign*w
    a = Q(7, 16)
    A = a+sign*24*tau
    u = Q(2, 9)
    z = A+u-y-sign*2*tau
    if sign == 1:
        assert u+a-x+tau/8 <= z
        assert floor(x) <= floor(y-tau/2)
        assert z+2*rho+floor(x) <= A+u-y+floor(y-tau/2)-tau
    else:
        assert u+a-x-tau/8 >= z
        assert floor(x) >= floor(y+tau/2)
        assert z-2*rho+floor(x) >= A+u-y+floor(y+tau/2)+tau


def exponents():
    for k in range(1, 1001):
        a = Q(k, 3001)
        beta = (a+Q(1, 3))/2
        assert 0 < a < beta < Q(1, 3)
        assert Q(1, 2)-beta > beta/2
        assert (1-beta)/2 > a
        assert Q(2, 3) > 2*a
        assert 1-a > 2*a
        assert Q(1, 3) > a and Q(9, 25) > a
        assert Q(1, 2)*(Q(6, 5)**2)/2 == Q(9, 25)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(790)
    for _ in range(10000):
        b = rng.randint(12, 10**6)
        N = rng.randint(1, b)
        x, y = sorted(Q(rng.randint(0, 97*b), 97) for _ in range(2))
        groups(b, N, x, y)
        tau = Q(1, rng.randrange(100, 10000))
        z = Q(rng.randint(-3000, 3000), 1000)
        w = tau*rng.randint(10, 20)/10
        test_argument(z, w, tau, 1)
        test_argument(z, w, tau, -1)
    exponents()
    print("10000 partitions, 20000 one-sided comparisons, 1000 exponent choices")
