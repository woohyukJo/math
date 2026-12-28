"""Endpoint and dyadic bounds in UnitDrop."""
from fractions import Fraction as Q
from math import ceil, floor


def heights(n):
    tests = 0
    for k in range(-2*n, 2*n+1):
        z = Q(k, n)
        for delta in range(n):
            u = Q(delta, n)
            y = z+u
            extra = 1+u-(floor(y)-ceil(z)+1)
            assert extra >= u
            if floor(y) == floor(z) and z != floor(z) and y != floor(y):
                assert extra == 1+u
            if y-floor(y) > u or 0 < z-floor(z) < 1-u:
                assert floor(y) == floor(z) and z > floor(z) and y > floor(y)
            tests += 1
    return tests


def intervals(r):
    count = 0
    z = Q(0)
    while z < Q(1, 2):
        v = min(Q(1, 2), 2*z if z else r)
        assert v-z <= 2*(1-v)*min(1, r+z)
        z = v
        count += 1
    assert 2**count * r >= 1
    end = 1-r/2
    while z < end:
        v = min(end, (1+z)/2)
        assert v-z <= 2*(1-v)*min(1, r+z)
        z = v
        count += 1
    assert (1 << count) * r*r <= 8
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("endpoint configurations", sum(heights(n) for n in (7, 16, 31, 64)))
    total = 0
    for m in range(2, 101):
        for n in (1, 2, 3, 2**m-1, 2**m):
            total += intervals(Q(n, 2**m))
    assert 16*2048+1 <= 2**18
    print("dyadic intervals", total)
