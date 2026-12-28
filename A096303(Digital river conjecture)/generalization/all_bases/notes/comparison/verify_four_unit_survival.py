"""Exact arithmetic checks for FourUnitSurvival. No large-order search."""
from random import Random


def digits(x, b):
    assert x >= 0
    s = 0
    while x:
        x, d = divmod(x, b)
        s += d
    return s


def scale_checks():
    # The large-order parameters are tested at the least possible r and q.
    # Powers used only via their exponents are not expanded.
    for b in range(128, 2049):
        assert (b+2)//3+(b-1+1)//2+3 < b
        assert 160*20**(b-1) < b**(b-3)
        assert (b-1)*(b+1) <= b*b
        r = b**20
        R = r**20
        p = r**8
        assert 400*r < R
        assert p+1000*r < R
        assert p > 10*r**4+20*r
        assert 3*(b+1)*r**12*8 < R*(b-1)
        assert 10*(r**2)**2 < p-1
        assert 160+1 <= b**(b-3)+1
        assert 20*20+1 < r//2
        # Initial recovery. For q >= R the logarithmic term divided by q
        # decreases. At R the ceiling of the logarithm is 400.
        assert 2*(2*p+6+401+5) < R
        assert 8*b*R < r**32 and 32*20 < p
        assert 2*(p+2) < r**12
        assert 2*b*(101*r+4) < r**2-1


def gaps(b, rng):
    D = b-1
    # Finite representatives of all four digit scales. The inequality
    # is tested near the top carries and at random points.
    small = [2, 3, b, b+2]
    p, q, e = b+4, 4, 3
    assert D*p <= b**q and D*q <= b**e and D*e <= b**2
    W = b**p+b**q+b**e+b*b
    assert W % D == 4
    for d in range(1, b*b+1, D):
        assert d+digits(d, b) <= b*b+1
    # Keep the explicit digit tests short.
    for n in small:
        t = b**n
        for v in [t-1, t//2, rng.randrange(t)]:
            assert v+digits(v, b) < t+D*n
    for v in (W, W-1, W-b*b, b**p-1, b**p+b**q-1):
        w = v-(v-4)%D
        assert w+digits(w, b) <= W+4
    for _ in range(100):
        w = rng.randrange(W)
        w -= (w-4)%D
        if w >= 0:
            assert w+digits(w, b) <= W+4


def charts(b, rng):
    D = b-1
    s = lambda y: digits(y, b)
    for _ in range(400):
        h = rng.randint(6, 25)
        n = rng.randint(6, 25)
        P, T = b**h, b**n
        j = n-h
        q = h+rng.randrange(5)
        k = b*rng.randrange(1, b*b)+rng.randint(1, D)
        Y = k*b**q
        C = k*b**(q+j)
        A = rng.randint(-b, b)
        v = rng.randrange(b**q)
        t = rng.randrange(b**(q+j))
        assert s(C-1-t)-s(Y-1-v) == D*j+s(v)-s(t)
        assert (Y-C) % D == 0
        l = rng.randint(1, b-1)
        i = rng.randrange(l*T)
        assert s(i)+s(l*T-1-i) == D*n+l-1
        z = rng.randrange((i//T+1)*P)
        assert s(Y+z)-s(C+i) >= s(z)-s(i)
        assert s(Y-1-v)-s(C+i) >= D*q-1-s(v)-s(i)
        w = rng.randrange(l*P)
        v = rng.randrange(P)
        assert 1+s(w) <= D*h-s(v)+s(w+v+1)
        assert (C-T)%b**n == 0 and (Y-P)%b**h == 0
        # One physical fall below the next level on the coarser mesh.
        x = Y+rng.randrange(b**q)
        time = C-1-t
        assert Y-1-(x+s(x)+A-s(time)) <= D*(q+j)-A-2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    scale_checks()
    rng = Random(501)
    for b in (128,129,173,251,512,1024,4096,10**11+3):
        charts(b, rng)
        if b < 256:
            gaps(b, rng)
    print("1921 scale tests and 3200 unequal-order charts passed.")
