"""Checks for the two-sided comparison with digits -1 through b-2."""
from collections import Counter
from random import Random


def centered(b, x):
    total = 0
    while x:
        x, digit = divmod(x+1, b)
        total += digit-1
    return total


def digit_sum(b, x):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def signed(b, B, y):
    q, r = divmod(y, B)
    return q+digit_sum(b, r)


def verify_words(rng, counts):
    for b in range(3, 52):
        D = b-1
        for n in range(1, 19):
            B = b**n
            a = (B-1)//D
            for y in [-B, -B+1, -1, 0, 1, B-1, B, (b-1)*B-1,
                      rng.randrange(-B, (b-1)*B)]:
                assert centered(b, y-a) == signed(b, B, y)-n
                assert (centered(b, y-a)-(y-a)) % D == 0
                assert centered(b, b*y) == centered(b, y)
                counts["digit formulas"] += 1
            assert a+B == (b*B-1)//D
            assert B-a == 2*B-(b*B-1)//D
            assert b*B-(a+B)-(B-a) == (b-2)*B
            counts["clock formulas"] += 1


def verify_paths(rng, stats):
    for b, n in [(9, 2), (10, 2), (14, 2), (17, 2), (24, 2), (12, 3)]:
        B, D = b**n, b-1
        a = (B-1)//D
        for _ in range(20):
            c = rng.randrange(-2, 4)
            t, x = -a, rng.randrange(-B//2, B//4)-a
            p = (x-t+c-1) % D
            y, Y = x+a, x+a+B
            for i in range(2*B):
                if not (-B <= y < (b-1)*B and -b*B <= Y < (b-1)*b*B):
                    stats["truncated examples"] += 1
                    break
                assert t == i-a
                y += signed(b, B, y)+c-signed(b, B, i)
                Y += signed(b, b*B, Y)+c-signed(b, b*B, i+B)
                x += centered(b, x)+c-centered(b, t)
                t += 1
                p = 2*p % D
                assert x+a == y == Y-B
                assert (x-t+c-1) % D == p
                stats["simultaneous updates"] += 1
                if i+1 == B:
                    v = y-2*B
                    assert Y == 3*B+v and x == 2*B-a+v
                    assert (v+c) % D == p
                    stats["common cuts"] += 1
            else:
                stats["two full cells"] += 1

            m = rng.randrange(1, b-2)
            V = B//b
            old = B+a
            # A small error in a negative grid value has the same
            # integer chart under either representation.
            z = -m*B+rng.randrange(-B//8, B//8)
            assert centered(b, z-old) == signed(b, b*B, z)-n-1
            assert -old+B == -a and -a+V == -(V-1)//D
            stats["negative cuts"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    total = Counter()
    verify_words(Random(154), total)
    verify_paths(Random(155), total)
    assert total["two full cells"] > 0
    print(dict(total))
