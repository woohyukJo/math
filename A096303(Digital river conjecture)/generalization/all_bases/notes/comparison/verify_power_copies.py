"""Centered copies at one or more digit positions, with direct iteration."""
from collections import Counter
from random import Random

from verify_centered_digits import centered, digit_sum


def rep(b, n):
    return (b**n-1)//(b-1)


def charts(rng, stats):
    for b in [13, 19, 31, 83, 521]:
        for _ in range(1500):
            n = rng.randrange(2, 21)
            B, a = b**n, rep(b, n)
            j = rng.randrange(1, (b-4)//2)
            i = rng.randrange(-a, B-a)
            z = rng.randrange(-B-a, 3*B-a)
            assert centered(b, i+j*B) == centered(b, i)+j
            assert centered(b, z+2*j*B) == centered(b, z)+2*j
            c = rng.randrange(-b//5, b//4)
            local = z+centered(b, z)+c+j-centered(b, i)
            y = z+2*j*B
            assert y+centered(b, y)+c-centered(b, i+j*B) == 2*j*B+local
            stats["digit charts"] += 1


def parts(rng, stats):
    for b in [12, 24, 59, 138, 209]:
        for _ in range(2000):
            top = rng.randrange(2, 29)
            powers = sorted([top]+[rng.randrange(top) for _ in range(rng.randrange(1, b//4))],
                            reverse=True)
            t = sum(b**n for n in powers)
            r = powers[-1]
            assert digit_sum(b, t) == len(powers)
            v = t % b**top
            assert v-rep(b, r) >= 0
            assert v+b**r-rep(b, r) <= b**top-rep(b, top)
            rem = t
            for k in powers:
                rem -= b**k
                assert rem >= 0
            assert rem == 0
            stats["nested cuts"] += 1


def path(b, n, j, c, v, stats):
    B = b**n
    a = rep(b, n)
    y = -a+v
    x = y+2*j*B
    for i in range(-a, B-a):
        if not -B <= y+a < 3*B:
            stats["outside the sample chart"] += 1
            return
        x += centered(b, x)+c-centered(b, j*B+i)
        y += centered(b, y)+c+j-centered(b, i)
        assert y+2*j*B == x
        stats["paired steps"] += 1
    stats["complete copies"] += 1


def compose(rng, stats):
    # Injections with growing finite domains, including repeated digits.
    for _ in range(1000):
        r = rng.randint(1, 12)
        b = 19
        orders = sorted([rng.randrange(2, 13) for _ in range(rng.randint(1, 8))],
                        reverse=True)
        images = list(range(r))
        for n in orders:
            next_size = r+rng.randrange(3)
            perm = rng.sample(range(next_size), r)
            images = [perm[i] for i in images]
            r = next_size
        assert len(set(images)) == len(images)
        assert len(orders) == digit_sum(b, sum(b**n for n in orders))
        stats["compositions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    result = Counter()
    charts(Random(155), result)
    parts(Random(156), result)
    for b in (17, 21, 24):
        for j in (1, 2, 3, 4):
            for c in range(-3, 3):
                for z in (-b, -2*b, -3*b):
                    path(b, 2, j, c, z, result)
    compose(Random(157), result)
    assert result["complete copies"]
    print(dict(result))
