"""Certificates for DeepPassage, MeshPassage and MeshTracking.

The reverse comparison on the units digit is a finite proof obligation.
The random checks below test identities only. The separate short word
uses verify_cell_ceiling.c and verify_uniform_ceiling.c.
"""
from fractions import Fraction as Q
from random import Random


def digits(x, b):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def deep():
    b = 128
    # log(128) < 4.86 by a lower Taylor polynomial for exp.
    t = s = Q(1)
    for j in range(1, 21):
        t *= Q(486, 100) / j
        s += t
    assert s > b
    lam = Q(115, 100) * Q(486, 100) / b**2
    assert lam*b < Q(5, 100)
    assert 1-lam*b/2 > Q(97, 100)
    assert 1/(1-lam*(b+4)) < Q(105, 100)
    assert Q(9, 10)*Q(107, 100) < Q(97, 100)
    assert Q(105, 100)*(1+Q(1, 120)**20) < Q(106, 100)*(1-Q(1, 120)**20)
    assert Q(115, 100)*(Q(91, 100)-Q(1, b)) > 1
    assert Q(21*b, 10)/(Q(97, 100)*b)**3/(1-Q(100, 97*b)) < Q(1, 1000)
    assert 40*(4*b**4+2)*2*b**4+82 < b**10
    # Divide by b^3 before applying the scale-independent bounds.
    assert Q(1, b)/(Q(60, 100)*(Q(60, 100)-Q(1, b))**2) < Q(4, 100)
    err = Q(1, b)/((1-Q(1, 2*b))*(1-Q(3, 2*b))**2)
    assert err < Q(9, 1000)
    assert err/(1-err) < Q(1, 100)
    assert Q(1, b-1) < Q(9, 1000)
    assert Q(1, b) < Q(8, 1000) and Q(2, b) < Q(16, 1000)
    assert 120*25**13 < b**16
    assert 2*b*25 < b**10
    assert b**3+7*b <= b**4//40
    assert 14*b**12 < b**16


def reverse_words():
    """Every initial clock is covered by the floor reset in each word."""
    largest = Q(0)
    for b in range(128, 1024):
        floor = x = 25*b
        for word in range(2):
            entry = x
            for d in range(b-1, -1, -1):
                assert x < b*b
                q, r = divmod(x, b)
                # The maximum of F on [0,x] occurs at x or at qb-1.
                f = x+q+r
                if q:
                    f = max(f, q*b-1+q-1+b-1)
                x = max(floor, f-(b//2+7)-d)
                largest = max(largest, Q(x, b*b))
                assert 4*x < b*b
            if word:
                assert x <= entry
    return largest


def tracking():
    for b in range(128, 4097):
        n = max(24, 1+(b-1).bit_length())
        a = b//2+2
        D = b-1
        q = b//2+2+(3*b+7)//8
        assert 10*q <= 9*b
        assert 16*n <= 3*b
        assert 85*24*D*((b+15)//16+2) > 100*(b*b+b)
        assert (n+1)*D+((b+15)//16+2)*(2*D+a) < b*b
        assert D+7-(b+1)//2 >= 6+b//2
        assert 10*(6*b+b//2) < b*b
        if b >= 1024:
            assert Q(431*b, 1000*(b-2).bit_length())-Q(114, 100) > n+2
        # Critical positive gap. Only the residue 1 mod D is needed.
        if b <= 512:
            assert max(d+digits(d, b) for d in range(1, b*b+1, D)) == b*b+1


def identities():
    rng = Random(435)
    for b in (128, 129, 137, 254, 257, 1000, 4095, 4096, 10**12+7):
        D = b-1
        s = lambda x: digits(x, b)
        n = max(24, 1+(b-1).bit_length())
        B = b**n
        T = B//b
        for _ in range(250):
            order = n+rng.randrange(6)
            Y = (1+b*rng.randrange(1, b**5))*b**order
            C = Y//b
            v = rng.randrange(b**order)
            i = rng.randrange(b**(order-1))
            assert s(C-1-i)-s(Y-1-v) == s(v)-D-s(i)
            assert s(Y-1-v) == s(Y)-1+D*order-s(v)
            l = rng.randrange(1, (b+1)//2)
            t = rng.randrange(l*T)
            assert s(t)+s(l*T-1-t) == D*(n-1)+l-1
            z = rng.randrange((t//T+1)*B)
            assert s(Y+z)-s(C+t) >= s(z)-s(t)
            assert (Y+z-C-t-z+t) % D == 0
            g = rng.randrange(6, b//2+2)
            assert (Y-1-v+s(Y-1-v)+g+1-s(C+t)-Y
                    >= -v-1+D*order-1-s(v)+g+1-s(t))
            # Subtracting the same number of cells gives the same phase.
            j = b-l
            assert s(j*T+t) == j+s(t)
            y = rng.randrange(l*B)
            assert s(j*B+y) == j+s(y)
            assert (j*B+y-j*T-t+g-1) % D == (y-t+g-1) % D
            assert b**n > 2*b*b*n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    deep()
    tracking()
    identities()
    print("896 reverse-word certificates. Largest ratio", reverse_words())
    print("Deep-clock bounds and mesh identities passed.")
