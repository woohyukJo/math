"""Check the eleven mass steps using direct decimal digit sums.

This uses exact fractions, direct summation and a scan of every intermediate
clock prefix. The Lean checker evaluates prefix sums recursively instead.
"""
from fractions import Fraction
from itertools import accumulate

ROUTE = [
    (200, 300, 226), (500, 1000, 724), (1000, 2000, 1302),
    (1100, 2200, 2123), (1200, 3000, 2343), (2000, 10000, 4017),
    (4100, 12200, 12130), (6400, 15000, 14702), (7000, 16000, 15341),
    (9000, 19000, 18267), (9606, 20001, 20001),
]


def digits(n):
    return sum(map(int, str(n)))


def check():
    r = Fraction(7, 8)
    scale = sum(r**j for j in range(10))
    mass = list(accumulate((r**digits(j) for j in range(20001)), initial=0))
    factor = Fraction(2108 * 998, 10004) / (r * scale**3)
    x = t = 0
    for y, u, z in ROUTE:
        assert x < y < 10000 and t <= z <= u <= 100000
        cost = mass[z] - mass[t] + scale**(-12)
        assert cost < factor * (mass[y] - mass[x])
        if z < u:
            assert digits(z) >= digits(y) + 2
            assert all(digits(j) >= digits(y) + 3 for j in range(z + 1, u))
        x, t = y, u
    assert x + 1 < 10000 and 1000 * t >= 20000001
    print(len(ROUTE), "steps checked. Final position and time prefixes", x, t)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check()
