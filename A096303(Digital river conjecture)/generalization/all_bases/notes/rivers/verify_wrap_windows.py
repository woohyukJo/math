"""Integer and rational checks for NextFastTable, WrapWindows, FixedFastTransfer."""
from fractions import Fraction as F
from random import Random
from verify_early_release import digits
from verify_short_release import exp_bounds


def constants():
    # Bounds at the left endpoints. The other directions follow by
    # decreasing log(b)/b, 1/b and (2 + 0.13 log(b))/b.
    B = 1024
    ln = F(694, 100)
    assert exp_bounds(ln)[0] > B
    assert exp_bounds(ln/10)[0] > 2
    assert F(1042, 1000)*(F(90, 100)+F(5, 128)) < 1
    assert 5*(2*7+2) <= 128-5
    x = ln*(B+7)/(F(95, 100)*B*B)
    assert x < F(73, 10000)
    assert x+F(3, B) < F(11, 1000)
    assert 1-x > F(99, 100)
    assert (1+F(7, B))/(F(95, 100)*(1-x)) < F(107, 100)
    assert F(99, 100)*(F(13, 100)-F(1, B)) > F(107, 100)*F(116, 1000)
    assert F(11, 100)+F(6, B) < F(116, 1000)
    assert F(60+35, 100)+F(9, B)+F(32, 1000) < 1
    assert F(60+12+11, 100)+F(2, B)+F(32, 1000) < 1
    assert F(82, 100)-F(30, 100)-F(3, B)-F(11, 1000) > F(505, 1000)
    z = F(655, 100)
    den = 1-1/exp_bounds(z)[0]
    L = B*den/z
    assert L > exp_bounds(z*F(60, 100))[1]
    t = z*(F(505, 1000)-F(1, B)-F(12, 100))
    assert 1/L+1/(exp_bounds(t)[0]*den) < F(9, 100)
    assert 1-1/exp_bounds(z*(F(2, 100)-F(1, B)))[0] > F(9, 100)
    eps = F(13, 100)*ln
    assert F(15, 1000)*B > 10+eps
    assert F(2, 100)*B > 9+eps
    assert F(5, 1000)*B > 3+eps
    assert F(13, 100)*ln*11/10 < 1
    for b, factor in ((1024, 2), (2048, 3)):
        loss = F(83, 100)*b*factor/((F(46, 100)*b-1)*(F(11, 100)*b-3))
        assert loss < F(35, 1000)
    area = F(287, 1000)*F(6, 100)+F(227, 1000)*F(12, 100)
    assert area == F(4446, 100000)
    assert area-4*F(29, 100)/B > F(4, 100)


def bands():
    for b in range(1024, 4097):
        D = b-1
        n = 18*b//100
        lower = (n-2)*287*b
        m = 6*b//100
        # Sum the two pieces in units of M'/(1000 b D).
        lower -= (n-m)*(500*(n+m+1)-60*b)
        assert lower > 40*b*D
        assert 1000*(b-n) > 800*D+290
        assert 1000*(b-3)-3 < 1000*D
        assert 505*b//1000 > D//2
        for u in (1, b//8, 415*b//1000, 415*b//1000+1, D//2):
            assert u*((415*b+1000*u-1)//(1000*u))*1000 <= 830*b


def charts(b, rng):
    D = b-1
    s = lambda x: digits(b, x)
    g = rng.randint((b+2)//3, b//2+1)
    h = rng.randint(6, 14)
    M = b**h
    Q = M//b
    d = rng.randint(3, 11*b//100)
    k = b-d
    x = rng.randrange(Q//(5*b))
    x += (1-2*k-x) % D
    L = Q-x
    assert Q-Q//(4*b) <= L <= Q and L % D == 2*k % D
    n, rem = divmod(D*h+k+k*M-L, D)
    assert rem == 0
    for j in range(7):
        q = d+j
        prefix_cost = D*(n-1-h)-j
        assert D*n-D*h-k+g+1-prefix_cost == g+q
        assert k*M+g+1-prefix_cost == g+q+L
        for w in (rng.randrange(k*M), k*M+rng.randrange(2*D*h+1)):
            z = w-k*M
            dig = s(z)+1 if z >= 0 else D*n-s(-1-z)
            actual = w+dig+g-prefix_cost
            rest = w if z < 0 else z
            shifted = rest+s(rest)+g+q+(L if z >= 0 else 0)
            assert actual == shifted
            assert (z+1+g-prefix_cost-1-(w+g+q-1)) % D == 0
        l = rng.randrange(2, b-q+1)
        t = b-q+1-l
        assert -(j+1)*M+(q-1+l)*Q == -j*M-t*Q
        m = 1+rng.randrange(t*Q)
        y = rng.randrange((t+1)*M)
        assert s((l-1)*M+y)+g+q-s((q-1+l)*Q+m-1) == s(y)+g-s(m-1)
    A = g+d+1-2*D
    for z in (rng.randrange(Q), -1-rng.randrange(Q)):
        dig = s(z) if z >= 0 else D*(h-1)-1-s(-1-z)
        t = rng.randrange(Q//b)
        assert s(Q+z)+g+d-s(M-Q//b+t) == dig+A-s(t)
    W = Q+rng.randrange(-D*h, D*h)
    tag = (W-k+g-1) % D
    c = W+s(W)-Q+g
    assert W-k*M+D*n-s(k*M-1-W)+g-1 == x+c
    assert (x+c+g-2-2*tag) % D == 0
    # Inner order is held symbolically as it can already be enormous.
    d2 = rng.randint(3, 18*b//100)
    k2 = b-d2
    L2 = M//100
    L2 += (2*k2-L2) % D
    r, rem = divmod(D*h+k2+k2*M-L2, D)
    assert rem == 0
    vcost = 6+k2-d+D
    for j in range(7):
        pref = D*(r-1-h)-vcost+j
        assert D*r-D*h-k2+A-pref == g+7-j
        assert k2*M+A-pref == g+7-j+L2
        assert (k2*M+g+7-j-A+pref) % D == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    constants()
    bands()
    rng = Random(470)
    for b in (1024, 1025, 1091, 2048, 2049, 4095, 4096, 10**8+3):
        for _ in range(300):
            charts(b, rng)
    print("Rational margins, 3073 band sizes, 2400 pairs of signed charts passed.")
