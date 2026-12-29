"""Integer tests for SparseCenters. No search over river trajectories in a radix range."""
from fractions import Fraction as Q
from math import gcd, lcm, isqrt, prod


def prime(p):
    return p > 2 and p % 2 == 1 and all(p % d for d in range(3, isqrt(p)+1, 2))


def possible(k, w, u, j, ps=()):
    # Complete a partial factorization without a cutoff on the primes.
    a, c = prod(ps), prod(p-1 for p in ps)
    assert k*c > u*a
    lo = ps[-1]+2 if ps else 3
    if j == 1:
        p, rem = divmod(k*c+w, k*c-u*a)
        if rem or p < lo or not prime(p):
            return
        ps += (p,)
        L = lcm(*(p-1 for p in ps))
        assert k*prod(p-1 for p in ps) == u*prod(ps)+w
        if w % (prod(p-1 for p in ps)//L) == 0:
            yield u*prod(ps)//w+1
        return
    p = lo
    while k*c*(p-1)**j <= u*a*p**j+w:
        if k*c*(p-1) > u*a*p and prime(p):
            yield from possible(k, w, u, j-1, ps+(p,))
        p += 2


def table():
    rows = {
        2: [4], 3: [6, 36], 4: [4, 8, 16],
        5: [10, 15, 120], 6: [4, 6, 12, 36], 7: [7, 14, 210]
    }
    for k, row in rows.items():
        out = set()
        for u in range(1, k):
            for w in range(1, u+1):
                if u % w:
                    continue
                j = 1
                while w % (2**(j-1)) == 0:
                    out.update(possible(k, w, u, j))
                    j += 1
        print("quotient", k, "candidates", *sorted(out))
        assert sorted(out) == row
        if k < 7:
            assert max(out) < 128
    # The small-divisor estimate at the left endpoint and the band width.
    assert 128**35 < 6**128
    assert (Q(4, 5)-Q(1, 2)-Q(1, 7))*128 > Q(37, 2)


def digit_sum(x, b):
    assert x >= 0
    a = 0
    while x:
        x, d = divmod(x, b)
        a += d
    return a


def represent(b, g, x):
    if g == 1:
        return 0, 0
    d = gcd(b, g)
    assert d > 1
    a = x % d
    y = (x-a)//d * pow(b//d, -1, g//d) % (g//d)
    rest, cost = represent(b, g//d, y)
    z = a+b*rest
    assert (z-x) % g == 0
    assert digit_sum(z, b) <= cost+d-1
    return z, cost+d-1


def test(b, g):
    for x in range(g):
        represent(b, g, x)
    D = b-1
    n = 8
    P, B = b**n, b**3
    A = B-3*D+(b+1)//2+8
    new = P-D*n-A
    s = lambda x: digit_sum(x, b)
    for c in (1-((3*b+7)//8), 0, (b+2)//3):
        d = P-D*n-c
        q = (new-d-1) % D+1
        t = (d+q-new)//D
        assert 1 <= q <= D and t >= 2 and new-1+D*t+1-q == d
        # The formula is independent of the size of t.
        for r in (2, 3):
            for i in range(q):
                assert s(b**r-q+i) == D*r+1-q+i
            assert s(b**r-q-1) == D*r-q
    for y in (0, b**5, 2*b**5, b**7+b**4, P-b**5):
        L, k = 1, 0
        while L < P and y % (L*b) == 0:
            L *= b
            k += 1
        for i in (0, 1, b-1, b, b**2-1):
            for z in (-L, -9, -1, 0, 1, 5, L-1):
                x = (i+1)*P-1-y-z
                got = (i+2)*P-1-y-(x+s(x)+new)
                if z < 0:
                    p = 0 if y else 1+s(i)-s(i+1)
                    expect = z+D*k-1-s(-1-z)+A+s(y)-s(i)+p
                else:
                    expect = z+s(z)+A+s(y)-s(i)
                assert got == expect
    for x in (0, 1, b+2, b*b-1):
        assert P-1-(x+s(x)+new) == D*n+A-1-x-s(x)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    table()
    for item in ((128, 16), (129, 27), (210, 90), (324, 144), (256, 1)):
        test(*item)
    print("SparseCenters: arithmetic, rotations, origins and signed charts passed")
