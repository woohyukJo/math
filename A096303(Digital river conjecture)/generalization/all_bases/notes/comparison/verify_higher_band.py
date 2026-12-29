"""Check the inequalities and sample the signed identities of HigherBand."""
from fractions import Fraction as Q
from itertools import accumulate
from math import factorial


def s(x, b):
    assert x >= 0
    z = 0
    while x:
        x, y = divmod(x, b)
        z += y
    return z


def budget():
    b = 128
    assert sum(Q(5)**j/factorial(j) for j in range(9)) > b
    assert Q(5, 128)*Q(b**2, (b-1)*(b**2-1)) < Q(1, 1000)
    assert Q(4, 5)+Q(1, 10)+Q(1, b) < Q(91, 100)
    assert Q(91, 100)/(1-Q(2, 1000)) < (1-Q(1, 1000))*(Q(b, 10)-2)/10
    assert Q(91, 100000) < 1-Q(1, 1000)
    assert 3*b**3*7 < b**6
    assert 1+Q(2, b) < Q(102, 100)
    # For j >= b**2, 1.02 Dj has at most j/4 digits.
    # A stronger bound is 2bj < b**floor(j/4), by blocks of four.
    assert 2*b*(b*b+7) < b**4 and b*b//4 >= 4
    assert Q(102, 100) < 2*Q(3, 4)
    for b in (128, 129, 137, 171, 256, 577, 1024):
        d = b-1
        for v in (3, b//16):
            B = b**v
            a = B-v*d
            assert a-v*d*(B//b-1) <= -B
            assert b*(2*d*(B//b-1)+d) < 2*d*(B-1)
            assert a+d*(B-1) == B*b-(v+1)*d
            assert a-d*(B//b-1) == B//b-(v-1)*d
            assert B > 30*d and 2*B//d >= b*b
            assert (b+1)//2+v+5 < 4*b//5


def tails():
    # Stronger tilt has a smaller terminal mass inside every digit.
    for b in (5, 11):
        r0, r1 = Q(999, 1000), Q(99, 100)
        def masses(r):
            Z = sum(r**i for i in range(b))
            return Z, [Q(0), *accumulate(r**s(k, b)/Z**3
                                         for k in reversed(range(b**3)))]
        Z0, u = masses(r0)
        Z1, v = masses(r1)
        for j in range(b):
            start = j*b*b
            assert u[start] == r0**(b-j)*(1-u[b**3-start])
            ratio = (r1/r0)**(b-1-j)*Z0/Z1
            for i in range(start, start+b*b+1):
                assert v[i]-v[start] <= ratio*(u[i]-u[start])


def formulas(b, v):
    D, B = b-1, b**v
    c = (b+1)//2+v+4
    a = B-v*D+c
    W = 2*B+(v+1)*b+b//2
    assert 2*B+v*D < W
    for w in range(2*B, W):
        assert w+s(w, b)-c+1 < W
    for j in (1, 2, 5, 8):
        T = (b+3)*b**j
        Y = B*T
        for u in (1, 2, b-1, b+1):
            t = T-u
            for z in (0, 1, b, b*b-1):
                x = Y+z
                r = Y-1-(x+s(x, b)+a-s(t, b))
                assert r == D*j-a-2-z-s(z, b)-s(u-1, b)
                x = Y-1-z
                r = Y-1-(x+s(x, b)+a-s(t, b))
                assert r == z+s(z, b)-a-v*D-s(u-1, b)
                r = Y-1-(x+s(x, b)+a-s(T+u, b))
                assert r == z+s(z, b)-D*j+1-B-c+s(u, b)
    for t in (2, 3, b-1, b, b+1, b**2, b**2+1):
        for w in (0, 1, b-1, B-1, B, B+1, min(B*t-1, W-1)):
            x = B*t-1-w
            u, k = t, 0
            while u % b == 0:
                u //= b
                k += 1
            assert B*(t+1)-1-(x+s(x, b)+a-s(t, b)) <= w+s(w, b)-c+1-D*k
    for l in (2, 5, 13):
        U = b**4
        I = b**l*(b*b+b+1)*U
        Y = B*(I-2*U)
        for w in (0, 1, U-1, B*U, 2*B*U-1):
            assert s(Y+w, b) == s(I, b)+D*l-2+s(w, b)
        for i in (0, 1, b, U//b-1):
            assert s(I+i, b) == s(I, b)+s(i, b)
            for r in (0, 1, b, U-1):
                x = B*I-1-r
                rr = B*I-1-(x+s(x, b)+a-s(I+i, b))
                assert rr == r+s(r, b)+1-a-D*(l+v+1)-s(U//b-1-i, b)


def sample(b, v):
    n, D, B = v+2, b-1, b**v
    L, S = b**n, b**2
    for c in ((b+1)//2+v+5, 4*b//5):
        a = B-v*D+c
        for z in (0, -1, -b, B, B+3):
            for flag in (0, 1):
                x = z
                for t in range(S):
                    assert -L <= x < L
                    if x < 0:
                        p = flag*(1+s(t, b)-s(t+1, b))
                        x += D*n-1-s(-1-x, b)+a-s(t, b)+p
                    else:
                        x += s(x, b)+a-s(t, b)
                    if x >= L:
                        break
                # Only a finite observation. Large-order projection is separate.
                assert abs(x-L) <= 3*B and S-1-t <= 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    budget()
    tails()
    for b in (128, 131, 256):
        for v in (3, 4):
            formulas(b, v)
    sample(128, 3)
    print("HigherBand: weight budgets, tails, carries, shifts and signed samples passed")
