"""Integer arithmetic for IntervalLift and EarlyRelease.

The constants use rational bounds and monotonicity above 128.
The signed-coordinate examples do not simulate a large release.
"""
from fractions import Fraction as F
from random import Random

from verify_short_release import exp_bounds


def digits(b, x):
    assert x >= 0
    s = 0
    while x:
        x, low = divmod(x, b)
        s += low
    return s


def constants():
    b = 128
    e = F(1, b)
    margin = F(959, 1000)
    r = F(93, 100)
    assert r**41 < 1-r and r**-7+r**128 < 1+r**5
    r = F(915, 1000)
    L = sum(r**i for i in range(b))
    assert L > 11
    assert r**34/(1-r) < 1-e**3
    assert L*r**6 > 1+e**3
    assert (1+e**3)*r**-6*(1-r**8) < (1-e**3)*(1-r**b)
    assert 1-r**6+r**-2*(1-r**4) < 1-r**b
    assert 10*e < 1
    assert F(1042, 1000)*(F(30+38, 100)+8*e) < 1
    assert margin*(1-8*e)-2*e > F(85, 100)
    assert margin*(F(70, 100)-12*e)-2*e > F(54, 100)
    assert F(38+2, 100)+8*e < F(54, 100)
    assert F(38+30, 100)+3*e < F(71, 100)
    assert margin*(F(29, 100)*b-1) > 7
    assert F(8, 100)+6*e < F(127, 1000)
    assert F(8, 100)+5*e < F(12, 100)
    assert F(2, 100)*b+1 > 3
    assert F(4, 10)+9*e < F(50, 100)
    assert F(4, 10)+1-6*e > 1

    mass_den = 1-1/exp_bounds(F(7))[0]
    assert b*mass_den/7 > exp_bounds(7*F(38, 100))[1]
    for x, t, q, y in ((332, 226, 127, 140), (140, 409, 120, 42),
                       (42, 500, 0, 0)):
        assert margin*(F(60, 100)-2*e-F(x, 1000))-2*e > F(t, 1000)
        if y:
            p = 7*(F(t-q, 1000)-e)
            lhs = (7*e+1/exp_bounds(p)[0])/mass_den
            # Use the lower exponential bound for the lower mass.
            rhs = 1-1/exp_bounds(7*(F(y, 1000)-e))[0]
            assert lhs < rhs


def released(b, rng):
    D = b-1
    s = lambda x: digits(b, x)
    h = rng.randint(5, 11)
    M = b**h
    B = M//b
    k = 3*b//5
    Y = k*M
    L = M-11*B//2
    L += (2*k-L) % D
    order, rem = divmod(D*h+k+Y-L, D)
    assert not rem and M-23*B//4 <= L <= M-21*B//4
    c = rng.randrange(-(D//5), b//4)
    g = rng.randint(c+(32*b+99)//100, c+38*b//100)
    A = c+rng.randint(1, 3)
    q = b-k+A-g
    assert 4 <= q and 100*(q+3) <= 8*b+700
    assert k+q+4 < b
    assert g+q+b-6-k >= g+4
    for j in range(4):
        # The clock is prefix*M + i - 1, with prefix ending in D-j.
        cost = D*(order-1-h)-j
        a = g+q+j
        assert D*order-D*h-k+1+A-cost == a
        for i in (0, rng.randint(1, M-1)):
            for w in (rng.randrange(Y), Y+rng.randrange(D*h)):
                z = w-Y
                if w < Y:
                    old = Y+z+D*order+A-s(-1-z)-cost-s(i)
                    new = w+s(w)+a-s(i)
                else:
                    original_cost = cost-1+D*h if i == 0 else cost+s(i-1)
                    old = Y+z+s(z)+A-original_cost
                    new = z+s(z)+a+L-(D*h if i == 0 else 1+s(i-1))
                assert old == new
                assert (w-i+a-1-(z-cost-i+A)) % D == 0
    W = M+rng.randint(-D*h, D*h)
    assert W-Y+D*order+A-s(Y-1-W)-1 == W+s(W)-L+A
    assert 5*B <= W+s(W)-L+A <= 6*B
    for m in range(3):
        V = M*b**rng.randint(1, 10)
        x = rng.randrange(2*M)
        assert s(m*V+x) == s(x)+m
        v = rng.randrange(V)
        assert s(b*V-1-v)-s((b-m)*V-1-v) == m
    i = rng.randrange(M//b)
    z = rng.randint(-M, M-1)
    dig = s(z) if z >= 0 else D*h-1-s(-1-z)
    assert s(M+z)+A-s(M-M//b+i) == dig+A+1-D-s(i)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    constants()
    rng = Random(531)
    for b in (128, 129, 139, 256, 509, 1024, 1025, 4096, 10**10+7):
        for _ in range(250):
            released(b, rng)
    print("Rational bounds and 2250 four-word signed charts passed.")
