"""Algebra checks for SuccessiveTests. No height threshold is inferred."""

from random import Random
from verify_middle_launches import phase_check, s, signed


def launch(b, n, rng):
    p = b**n
    q, r = p//b, p//b**2
    shift = rng.randrange(1, b-1)
    end = rng.randrange(shift+1, b+1)
    c = rng.randrange(-b, b)
    steps = 0
    for v in [q, r]:
        for u in [0, 1, (b-1)*v-1, rng.randrange((b-1)*v)]:
            t = v+u
            z = rng.randrange(p)
            phase_check(z, t, c+1, z, u, c, b)
            assert s(z, b)+c+1-s(t, b) == s(z, b)+c-s(u, b)
            for tag in range(min(b-1, 8)):
                assert pow(2, u, b-1)*(pow(2, v, b-1)*tag) % (b-1) == (
                    pow(2, t, b-1)*tag % (b-1))
            steps += 1
    for t in [0, q, p-1, rng.randrange((end-shift)*p)]:
        for y in [0, 1, p-q, p, (end-shift+1)*p-1]:
            x, clock = (shift-1)*p+y, shift*p+t
            assert x < end*p and clock < end*p
            phase_check(x, clock, c+1, y, t, c, b)
            a = x+s(x, b)+c+1-s(clock, b)
            assert a == (shift-1)*p+y+s(y, b)+c-s(t, b)
            if y < 2*p:
                z = y-p
                assert y+s(y, b)+c == p+z+signed(z, p, b)+c+1
            steps += 1
    for t in [q, p-1, (b-1)*p-1]:
        z = rng.randrange((b-1)*p)
        phase_check(z, t, c+1, z+p, t, c, b)
        assert s(z+p, b) == 1+s(z, b)
        steps += 1
    return steps


def signed_release(b, n, c):
    p, q = b**n, b**(n-1)
    steps = 0
    for v in range(-3, 4):
        y, z = p-q+v, -q+v
        positive = negative = 0
        for t in range(q+1):
            if not -p <= z < p:
                break
            assert y == p+z
            assert (z-t+c) % (b-1) == (y-t+c-1) % (b-1)
            positive += z >= 0
            negative += z < 0
            y += s(y, b)+c-s(t, b)
            z += signed(z, p, b)+c+1-s(t, b)
            steps += 1
        assert negative > 0
        if c > 0:
            assert positive > 0
    return steps


def hold(b, rng):
    h = 7
    p, q, r = b**h, b**(h-1), b**(h-2)
    c = rng.randrange(-b, b)
    count = 0
    for j in range(3, b-3):
        for back in [1, 2]:
            t0 = (j-back)*q
            for u in [0, 1, q-1, rng.randrange(q)]:
                x = rng.randrange(p)
                assert s(t0+u, b) == j-back+s(u, b)
                phase_check(x, t0+u, c+j, x, u, c+back, b)
                assert s(x, b)+c+j-s(t0+u, b) == s(x, b)+c+back-s(u, b)
                count += 1
        assert p-(j-1)*q == (b-j+1)*q
        assert q//b**2 == r//b and q//b**3 == r//b**2
    return count


if __name__ == "__main__":
    random = Random(226)
    print("aligned translations", sum(launch(b, n, random)
                                     for b in range(5, 70) for n in range(4, 12)))
    print("signed steps", sum(signed_release(b, 4, c)
                             for b in range(6, 16) for c in [-1, 1, 2]))
    print("hold and period tests", sum(hold(b, random) for b in range(9, 140)))
