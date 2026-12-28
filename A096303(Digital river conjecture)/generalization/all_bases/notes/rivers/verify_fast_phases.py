"""Finite checks of the two-window and shifted launch calculations."""

from math import gcd
from random import Random
from verify_inner_rows import digit_sum as s


def shifts(b, rng):
    q, r = b**4, b**3
    d = b-1
    count = 0
    g = b//2
    for _ in range(200):
        a = -rng.randrange(0, b//15+1)
        j = g-a
        i = rng.randrange(405*b//1000+1)
        v, t = rng.randrange(q//20, q), rng.randrange((b-i)*r)
        x, u = (j+i)*q+v, i*r+t
        assert s(u, b) == i+s(t, b)
        assert s(x, b)+a-s(u, b) == s(v, b)+g-s(t, b)
        assert (x-u+a-v+t-g) % d == 0
        z = v-q
        assert z < 0
        assert s(x, b)+a-s(u, b) == 4*d-1-s(-1-z, b)+g+1-s(t, b)
        for flag in [0, 1]:
            end = b-flag-i
            assert end > b-j-i
            assert (b-j-i)*q+(i+flag)*q == (b-j+flag)*q
        count += 1
    return count


def covering(b, u, support, n, width):
    group, x = [], 1
    while x not in group:
        group.append(x)
        x = b*x % u
    for z in group:
        step = support*b*(b-1+z) % u
        # A target can be avoided at every index iff it misses the
        # intersection of the two permitted strings at every index.
        forced = set()
        common = set(range(width)) & {(b+i) % u for i in range(width)}
        for i in range(n):
            forced.update((i*step+y) % u for y in common)
        if len(forced) == u:
            return True
    return False


def progressions():
    covered = 0
    for b in range(201, 351):
        width = 405*b//1000
        for u in range(width+1, (b-2)//2+1):
            if gcd(b, u) > 1:
                continue
            for support in [1, 2]:
                if support == 2 and b % 2:
                    continue
                # An illustrative longer run. The asymptotic length is
                # handled by the argument with the complementary gap.
                assert covering(b, u, support, u, width)
                covered += 1
    return covered


def missing_arcs():
    count = 0
    for u in range(6, 75):
        width = u-u//5
        for b_mod in range(u):
            excluded = set(range(width, u))
            union = excluded | {(x+b_mod) % u for x in excluded}
            for step in range(u):
                for start in union:
                    n = 0
                    while n < 2*u and (start+n*step) % u in union:
                        n += 1
                    if n >= 4:
                        err = (2*step) % u
                        assert min(err, u-err)*n <= 6*u
                        count += 1
    return count


def rotation_steps():
    count = 0
    for b in range(29, 87):
        for ell in range(2, b):
            u = ell
            while gcd(b, u) > 1:
                u //= gcd(u, b)
            if u == 1:
                continue
            support = ell//u
            r = 10
            rsmall, q, p = (pow(b, t, ell) for t in [r-2, r-1, r])
            z = pow(q, -1, u)
            step = support*b*(b-1+z)
            assert (rsmall*step-support*(p+1-q)) % ell == 0
            assert (rsmall*b-q) % ell == 0
            count += 1
    return count


if __name__ == "__main__":
    rand = Random(230)
    print("shifted ordinary and signed starts", sum(shifts(b, rand) for b in range(60, 211)))
    print("two-window covers", progressions())
    print("missing arc configurations", missing_arcs())
    print("rotations", rotation_steps())
