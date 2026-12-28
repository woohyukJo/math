"""Signed digit and comparison-strip identities for PowerMargin."""
from collections import Counter
from fractions import Fraction as Q
from math import ceil, floor
from random import Random


def signed_sum(x, b, order):
    total = 0
    for _ in range(order):
        x, u = divmod(x, b)
        total += u
    return total+x


def check_cell(b, rng, counts):
    D = b-1
    j = rng.randrange(3, 10)
    P = b**j
    delta = rng.randrange(-b, 2*b)
    x = rng.randint(-5*P, 5*P)
    w = x+rng.randrange(-j, j+1)*D
    t = rng.randrange(5*P//b)
    J = x//(P//b)
    U = t//(P//(b*b))
    end = w+signed_sum(w, b, j)+1-delta-signed_sum(t, b, j-1)
    dx = w-J*(P//b)
    dt = t-U*(P//(b*b))
    cost = delta-J+U+D*(w//P-t//(P//b))
    new_end = dx+signed_sum(dx, b, j-1)+1-cost-signed_sum(dt, b, j-2)
    assert new_end == end-J*(P//b)
    assert (dx-dt-cost-(x-t-delta)) % D == 0
    assert (end-(t+1)-delta-2*(x-t-delta)) % D == 0
    counts["translated"] += 1


def check_count(b, rng, counts):
    D = b-1
    delta = rng.randrange(-2*b, 2*b)
    q = rng.randrange(b)
    u = rng.randrange(b)
    d = rng.randrange(D)
    n = rng.randint(-b*b, b*b)
    x = u+delta+q+d+D*n
    y = x+signed_sum(x, b, 2)+1-delta-signed_sum(q*b+u, b, 1)
    new_count = n+2*d//D-(u+delta+q-n+d)//b-x//(b*b)
    assert y == u+1+delta+q+(2*d % D)+D*new_count
    assert x+signed_sum(x, b, 2) <= x+D+signed_sum(x+D, b, 2)
    counts["low count"] += 1


def strip(tau, rng, counts):
    y = Q(rng.randint(-1000, 1000), 127)
    u = tau*Q(rng.randint(10, 20), 10)
    for sign in (1, -1):
        # Independent endpoint oscillations and adjustment of the digit argument.
        x = y-sign*u+rng.randint(-1, 1)*tau/16
        w = x+rng.randint(-1, 1)*tau/16
        dt = rng.randint(-1, 1)*tau/16
        if sign == 1:
            assert floor(w) <= floor(y-tau/2) <= ceil(y)-1
            assert dt-x <= -y+4*tau-tau
        else:
            assert floor(w) >= floor(y+tau/2) >= floor(y)
            assert dt-x >= -y-4*tau+tau
        counts["strip"] += 1


def exponents():
    for k in range(1, 1001):
        a = Q(k, 6001)
        assert 0 < a < Q(1, 6)
        assert Q(1, 2)-a > 2*a
        assert Q(1, 2) > 3*a
        assert Q(1, 3) > 2*a
        assert a < Q(1, 4)
        assert 1-a > 3*a
    assert Q(1, 2)-Q(1, 6) == 2*Q(1, 6)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(760), Counter()
    for b in (2, 3, 11, 67, 128, 257, 1024, 4099, 2**29+3):
        for _ in range(500):
            check_cell(b, rng, counts)
            check_count(b, rng, counts)
            strip(Q(1, rng.randrange(9, 10000)), rng, counts)
    exponents()
    print(dict(counts), "1000 exponent choices")
