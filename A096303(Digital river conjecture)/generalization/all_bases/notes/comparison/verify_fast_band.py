"""Arithmetic checks for FastBand and BandRows. Run without -O."""
from collections import Counter
from fractions import Fraction as F
from math import factorial
from random import Random

from verify_third_passage import digit_sum as s


def exp_sum(x, n):
    return sum(x**j/factorial(j) for j in range(n+1))


def constants():
    assert exp_sum(F(-44, 100), 4) < F(645, 1000)
    assert exp_sum(F(-77, 100), 7) > F(462, 1000)
    assert F(645, 1000)*(2-F(462, 1000)) < 1
    assert exp_sum(F(121, 100), 5) > F(10, 3)
    assert exp_sum(F(11, 2), 9) > 100
    assert exp_sum(F(486, 100), 14) > 128
    assert exp_sum(F(3), 10)+F(3**11, factorial(11))*F(4, 3) < 128*F(18, 100)
    x = F(1, 128)
    assert (F(86, 100)+x)/(F(92, 100)-x) < F(952, 1000)
    assert F(10, 9)*F(486, 100)*x*F(894, 1000) < F(39, 1000)
    assert F(952, 1000)/(1-F(39, 1000)) < 1
    assert 1-F(1, 127)-F(2, 126)-3*x > F(95, 100)


def stable(b, d):
    D = b-1
    return d % (D & -D) == 0


def choices(b, counts):
    D = b-1
    j, d = (2*b+24)//25, (43*b+49)//50
    low, high = 3*D//4+4, 39*b//50+1
    assert j+d < b and 50*(d+1-high) >= 4*b
    assert 4*(low-3) > 3*D and low-1 >= (b+1)//2+8
    assert low <= high <= D
    assert high+1-2*D <= -(D+1)//2-3
    assert high-D-d <= -(D+1)//2-3
    assert 4*(2*(b-1).bit_length()+2) <= b-5
    assert 20*(8*b+b//2) < 3*D*(b//2+1)
    if b >= 256:
        J, k = b//100, 0
        assert 150*J > b
        x = J
        while x > 1:
            y = (3*x+9)//10
            assert 0 < y < x and 10*y >= 3*x
            x, k = y, k+1
        assert low+k+2 <= high-J and k+3 < b
        counts["extra cells"] += 1
    counts["bands"] += 1


def count_barrier(b, rng, counts):
    D = b-1
    low, high = 3*D//4+4, 39*b//50+1
    for d0 in range(1, D):
        if not stable(b, d0):
            continue
        d = d0
        for _ in range(2*(b-1).bit_length()+2):
            if 2*d >= D and 4*d < 3*D:
                break
            d = 2*d % D
        else:
            raise AssertionError((b, d0))
        counts["phase windows"] += 1
        for a in (low, high):
            d, m = d0, rng.randint(-3, -1)
            i = rng.randrange(8, b**5)
            x = b*i+b-a+d+D*m
            z = (b-a+d-m)//b
            q = i+m+z
            assert q == x//b
            xn = x+s(x, b)+a-s(i, b)
            dn = 2*d % D
            mn, rest = divmod(xn-b*(i+1)-(b-a)-dn, D)
            assert rest == 0
            carry, Q = 0, b
            while Q <= max(q, i):
                carry += q//Q-i//Q
                Q *= b
            assert mn == m+2*d//D-z-carry
            if x < b*i:
                assert mn >= m
            counts["counts"] += 1
    for k in range(2, 110):
        a = rng.randint(low, high)
        K = D*k
        B = rng.randint(1, b-1)*b**k
        u, y = rng.randint(1, b-1), rng.randint(0, b-1)
        x, t = B+y, B//b-u
        z = B-1-(x+s(x, b)+a-s(t, b))
        assert z == D*(k-1)-a-2-y-s(y, b)-s(u-1, b)
        if z >= 0:
            x = B-1-z
            assert x+s(x, b)+a-s(B//b, b)-B == K+a-2-z-s(z, b)
        counts["large carry"] += 1


def physical(b, rng, counts):
    D = b-1
    m = D//(D & -D)
    for _ in range(120):
        h = rng.randrange(8, 25)
        P, Q = b**h, b**(h-1)
        A = 39*b//50+1
        p = rng.randrange(b-2)
        a = A-p
        d = P-D*h-A
        u = rng.choice((0, Q-1, rng.randrange(Q)))
        y = rng.choice((-1, -P, P-1, rng.randrange(-P, P)))
        t = p*Q+u
        x = (t+1)*P-1-y
        if y < 0:
            z = y+D*h+a-s(u+1, b)-s(-1-y, b)
        else:
            z = y+s(y, b)+a-s(u, b)
        assert x+s(x, b)+d == (t+2)*P-1-z
        assert (x+d+y-u+a-1) % D == 0
        l, i = p+1, rng.randrange(1, Q//4)
        lead, w = rng.randrange(1, 10), rng.randrange(20)
        steps = l*(Q+1)-i-lead
        assert steps == l*Q-lead-(i-1)+(l-1)
        hit = (l*Q-lead)*P-1-w
        tag = pow(2, lead, m)*(lead+w+a-1) % m
        assert (tag+pow(2, lead, m)*(hit+d)) % m == 0
        counts["physical"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    rng, tally = Random(270), Counter()
    for b in range(128, 20001):
        choices(b, tally)
        if b < 401:
            count_barrier(b, rng, tally)
            physical(b, rng, tally)
    print(dict(tally))
