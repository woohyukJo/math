"""Integer checks for ReverseFastTransfer and AllLargeBases.

This tests coordinate identities, the inverse interval and phase rotations.
It does not test the asymptotic threshold in the base.
"""

from math import gcd
from random import Random

from verify_inner_rows import digit_sum as s


def inverse(b, h, rng):
    d = b-1
    m, q = b**h, b**(h-1)
    k = (84*b+99)//100
    j = (83*b+9999)//10000
    g = b//2
    z, y = j*q, k*m
    constant = d*h+k+y-z
    samples = 0
    for eta in [-3*d*h, -2, -1, 0, 1, 2*d*h]:
        W = z+eta
        c = W+s(W, b)-z+g
        pi = (W-k+g-1) % d
        a = (j-2*k) % d
        assert (a+c+g-2) % d == 2*pi % d
        # Set the output first, including values far below Q.
        base = 30*d*h
        low = base+(2*pi-base-g+2) % d
        for v in [low, low+5*d, low+100*d, low+rng.randrange(200)*d]:
            x = v-c
            assert 0 < x < q//1000 and (constant+x) % d == 0
            n = (constant+x)//d
            L = z-x
            assert 8*m <= 1000*L <= 9*m
            assert d*n == d*h+k+y-L
            assert W+s(W, b)-L+g == v
            assert W-y+d*n-s(y-1-W, b)+g-1 == v
            assert v < (n-1)**12
            samples += 1
        # A varying output yields consecutive integer exponents.
        size = b**(h-2)
        first = (4*size+999)//1000
        first += (a-first) % d
        count = (6*size//1000-first)//d+1
        assert count > 2
        for i in [0, 1, count//2, count-1]:
            x = first+i*d
            assert 3*(size//b) <= x+c <= size//100
            assert (constant+x)//d == (constant+first)//d+i
            samples += 1
    return samples


def matched(b, rng):
    d = b-1
    passed = 0
    g = b//2
    for n in [3, 4, 7]:
        p, t = b**n, b**(n-1)
        for j in [1, 2]:
            times = [1, t-1] if j == 1 else [0, (b-2)*t-1]
            times += [rng.randrange((b-j)*t) for _ in range(60)]
            for u in times:
                x = rng.randrange((b-j)*p)
                y, i = j*p+x, j*t+u
                assert y+s(y, b)+g-s(i, b) == j*p+x+s(x, b)+g-s(u, b)
                assert (y-i+g-1) % d == (x-u+g-1) % d
                passed += 1
        v = 3*b
        y = p+v
        for u in range(1, min(100, t)):
            assert 0 <= v < p
            y += s(y, b)+g-s(t+u, b)
            v += s(v, b)+g-s(u, b)
            assert p+v == y
            passed += 1
    return passed


def prescribed_rotations():
    count = 0
    for b in range(3, 130):
        for ell in range(1, b):
            u = ell
            while gcd(u, b) != 1:
                u //= gcd(u, b)
            support = ell//u
            n = 1000
            while pow(b, n-1, u) != 1 % u:
                n += 1
            turn = pow(b, n-1, ell)
            assert turn % support == 0
            assert ell//gcd(ell, turn) == u
            reached = {(-i*turn) % ell for i in range(u)}
            assert reached == set(range(0, ell, support))
            count += 1
    return count


def words():
    checks = 0
    for length in range(4, 19):
        power = 2**length
        good = 0
        for x in range(power):
            if all((x >> j) % 16 != 9 for j in range(length-4, -1, -4)):
                good += 1
        assert good == 15**(length//4)*2**(length % 4)
        checks += 1
    for b in range(900, 2132):
        d = b-1
        for p in [(9*d+15)//16, 10*d//16]:
            if not 56*d <= 100*p <= 65*d:
                continue
            g = b//2
            v = (g-1-p) % d
            assert min(v+s(v, b), v+d) > d+g-1
            checks += 1
    return checks


if __name__ == "__main__":
    rand = Random(244)
    print("prescribed values and inverse intervals", sum(inverse(b, h, rand)
          for b in [40001, 100004, 131071] for h in range(5, 9)))
    print("one and two prefixes", sum(matched(b, rand) for b in range(11, 122)))
    print("phase rotations", prescribed_rotations())
    print("eligibility and binary words", words())
