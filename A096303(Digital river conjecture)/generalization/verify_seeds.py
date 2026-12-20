"""Finite drift seeds for GDRC, Python 3.10+. No packages or input files.

Run with python verify_seeds.py. The tower lift is a separate mathematical
argument. No attempt is made to evaluate the resulting enormous thresholds.
"""
from heapq import heappop, heappush

if not __debug__:
    raise SystemExit("Assertions must be enabled")

DRIFT = 128
LENGTH = 32
EXPECTED = {
    2: (663016,),
    3: (307176,),
    4: (462535, 462555),
    5: (187396,),
    6: (474812, 474943),
    7: (52324, 52428),
    8: (502262, 502267, 502361),
    9: (34976,),
    10: (1202056, 1202080, 1202145),
    11: (687412, 687556),
    12: (496170, 496238),
    13: (99964, 100040),
    14: (2606892, 2606976),
    15: (404136, 404264, 404268),
    16: (3474194, 3474237, 3474240, 3474319, 3474322),
    17: (20384,),
}


def cycles(b):
    m = b - 1
    while m % 2 == 0:
        m //= 2
    labels = {}
    for r in range(m):
        x = r
        while x not in labels:
            labels[x] = r
            x = (2 * x) % m
    assert all(labels[x] == labels[(2*x) % m] for x in labels)
    return m, labels


def digits(n, b):
    total = 0
    while n:
        n, r = divmod(n, b)
        total += r
    return total


def seed(b):
    d, h = DRIFT, LENGTH
    bound = d + (b-1)*h
    m, labels = cycles(b)
    count = len(set(labels.values()))
    points = list(range(bound+1))
    active = set(points)
    updates = 0
    while len(active) > count:
        x = heappop(points)
        active.remove(x)
        y = x + digits(x, b) + d
        assert x < y < b**h
        if y not in active:
            active.add(y)
            heappush(points, y)
        updates += 1
    assert tuple(sorted(active)) == EXPECTED[b]
    assert {labels[(x+d) % m] for x in active} == set(labels.values())
    return updates


def replay(b):
    # Independent replay. Use cycles on the full modulus (including tails),
    # digit sums computed in chunks, and a direct walk from each start.
    d, h = DRIFT, LENGTH
    D = b-1
    chunk = b
    while chunk < 512:
        chunk *= b
    sums = [0]*chunk
    for n in range(1, chunk):
        sums[n] = sums[n//b] + n % b

    def label(n):
        r = (n+d) % D
        for _ in range(D):
            r = 2*r % D
        least = r
        for _ in range(D):
            r = 2*r % D
            least = min(least, r)
        return least

    targets = {label(n): n for n in EXPECTED[b]}
    assert len(targets) == len(EXPECTED[b])
    assert max(targets.values()) < b**h
    for start in range(d + D*h + 1):
        goal = targets[label(start)]
        x = start
        while x < goal:
            t, y = x, x+d
            while t:
                t, rem = divmod(t, chunk)
                y += sums[rem]
            x = y
        assert x == goal, (b, start, goal, x)


def ternary_boundary():
    # A failed short deadline is not a pair of disjoint rivers.
    def step(x):
        return x + digits(x, 3) + 72

    def cross(x):
        while x < 81**2:
            x = step(x)
        return x

    x, y = cross(0), cross(22)
    assert (x, y) == (6648, 6628)
    while x != y:
        assert max(x, y) <= 12312
        if x < y:
            x = step(x)
        else:
            y = step(y)
    assert x == 12312


if __name__ == "__main__":
    ternary_boundary()
    for base in range(2, 18):
        steps = seed(base)
        replay(base)
        print(base, DRIFT+(base-1)*LENGTH, steps, EXPECTED[base], flush=True)
    print("All drift seeds passed both checks.")
