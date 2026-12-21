"""Integer checks for the finite pieces of the base-seven first passage."""

from verify_seven_cells import digits as s


def reverse(floor, entry, debit, cap):
    roof = [max(x + s(x) for x in range(k+1)) for k in range(cap+1)]
    v = cap
    for t in reversed(range(343)):
        v = max(floor, max(entry, roof[v]) - debit - s(t))
        assert v <= cap


def returns():
    def hit(c, m, i, x):
        while i < 49 and x < 49:
            assert x >= 0 or m >= 2
            x += (s(x) if x >= 0 else 6*m-1-s(-1-x)) + c - s(i)
            i += 1
        assert x >= 49

    for c in (1, 2):
        for i in range(49):
            for x in range(49):
                if i+1 <= x+c and (x-i+c-1) % 6 in (2, 4):
                    hit(c, 0, i, x)
        for m in range(6, 13):
            for i in range(11):
                for x in range(49):
                    if (x-i+c-1) % 6 in (2, 4):
                        hit(c, m, i, x)
        for m, bound in enumerate((13, 27, 85, 85), 2):
            for x in range(-bound-1, 0):
                if (x+c-1) % 6 in (2, 4):
                    hit(c, m, 0, x)


def scan(c, height, length, ceiling, endpoint):
    for initial in (2, 4):
        y = height
        for i in range(length):
            residue = (i-c+1+(-1)**i*initial) % 6
            y = max(x+s(x) for x in range(residue, max(height, y)+1, 6)) + c-s(i)
            assert y <= ceiling
        assert y <= endpoint


def terminal():
    power = 7**4
    origin = power-686
    for deficit in range(10, 29):
        if deficit % 6 not in (2, 4):
            continue
        t, x = origin, origin-deficit
        while x < power:
            x += s(x)+1-s(t)
            t += 1
            assert x >= 0 and t < power
        expected = (228, 4) if deficit % 6 == 2 else (186, 8)
        assert (power-t, x-power) == expected
        print("Initial deficit", deficit, "gives", expected)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for m, bound in [(2,13),(3,27),(10,85),(12,175),(16,285),(60,407)]:
        reverse(0, 6*m-2, 1, bound)
    reverse(0, 16, 1, 27)
    reverse(96, 0, 0, 530)
    reverse(366, 0, 1, 873)
    returns()
    scan(0, 120, 2401, 400, 102)
    scan(1, 54, 343, 401, 333)
    terminal()
