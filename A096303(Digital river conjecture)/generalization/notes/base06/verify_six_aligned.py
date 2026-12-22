"""Independent integer comparisons for Six.exit.

Compute signed states in absolute physical coordinates and use exhaustive
prefix maxima for the reverse recurrences.
"""
from itertools import accumulate

MODES = ((1, 1), (1, 2), (2, 2), (2, 3))


def s(x):
    assert x >= 0
    total = 0
    while x:
        x, r = divmod(x, 6)
        total += r
    return total


def accepts(a, c, t, x):
    return (x - t + c - 1) * pow(3, t, 5) % 5 in (a, 5-a)


def forward(m, c, t, x):
    origin = 6**m if m else 0
    v = origin + x
    while v < origin + 36 and t < 36:
        before = v
        v += s(v) + c - s(origin+t)
        t += 1
        assert v >= 0
        if m == 10 and before < origin:
            assert v >= origin + 36
    assert v >= origin + 36
    return t


def local():
    for a, c in MODES:
        starts = [(i, x) for i in range(36) for x in range(36)
                  if i+1 <= x+c and accepts(a, c, i, x)]
        for t, x in starts:
            forward(0, c, t, x)
        small = 0
        for m, cap in enumerate((10, 21, 63, 63, 63, 63), 2):
            for r in range(cap+1):
                if accepts(a, c, 0, -1-r):
                    forward(m, c, 0, -1-r)
                    small += 1
        returns = 0
        for m in (8, 9, 10):
            for t in range(7):
                for x in range(36):
                    if accepts(a, c, t, x):
                        forward(m, c, t, x)
                        returns += 1
        print("mode", a, c, "initial", len(starts), "small", small, "later", returns)


def reverse():
    maximum = list(accumulate((x+s(x) for x in range(1296)), max))
    for h, cap, length in ((10, 10, 36), (15, 21, 36), (50, 63, 36),
                           (60, 132, 216), (215, 263, 216)):
        v = cap
        for i in reversed(range(length)):
            v = max(0, max(h-2, maximum[v]) - 1 - s(i))
            assert v <= cap
        print("short", h, cap, length, v)
    for floor, cap, length in ((40, 593, 1296), (216, 1124, 7776)):
        v = cap
        for i in reversed(range(length)):
            v = max(floor, maximum[v] + 1 - s(i))
            assert v <= cap
        print("raised", floor, cap, length, v)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    local()
    reverse()
