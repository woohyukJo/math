"""Direct checks for the decimal two-cycle exit theorem, with exact maxima."""
from itertools import accumulate

MODES = ((0, 6), (1, 3), (1, 6))


def s(x):
    return sum(map(int, str(x)))


def phase(p, i):
    return p if i % 2 == 0 else -p


F = [i + s(i) for i in range(2000)]
G = list(accumulate(F, max))


def short():
    for h, bound in ((18, 36), (27, 90), (117, 180)):
        for c, p in MODES:
            for d in range(9):
                v = bound
                for i in reversed(range(100)):
                    # Maximize over all compatible deficits before the step.
                    inputs = [F[x] for x in range(v + 1)
                              if (i+d+c-1-x-phase(p, i+1)) % 9 == 0]
                    v = max(0, max([h-2] + inputs) - s(i) - c - d)
                    assert v <= bound
    print("short reverse words", 3 * len(MODES) * 9)


def long_and_return():
    for h, bound, extra in ((1000, 1839, 0), (108, 1177, 1)):
        v = bound
        for j in reversed(range(10000)):
            v = max(h, G[v] + extra - s(j))
            assert v <= bound
    times = []
    for h, bound, limit in ((18, 36, 5), (27, 90, 10), (36, 180, 10), (126, 1839, 19)):
        v = bound
        for j in range(limit):
            v = G[v] + 1 + s(j) - h
            if v < 0:
                times.append(j + 1)
                break
        assert v < 0
    print("long reverse words 2, recovery times", times)


def local():
    cases = 0
    for c, p in MODES:
        for m in (0, *range(2, 15)):
            # m=0 denotes the unshifted initial test.
            limit = 99 if m == 0 else (10 if m < 14 else 21)
            for i in range(limit + 1):
                for x in range(100):
                    if (x+c-i-1-phase(p, i)) % 9:
                        continue
                    if not m and (x+c < i+1 or (c == 0 and i % 10 > 2)
                                  or (c == 1 and p == 6 and 3 <= i < 8)):
                        continue
                    cases += 1
                    z = x
                    for t in range(i, 100):
                        prev = z
                        if prev >= 0:
                            z += s(prev) + c - s(t)
                        else:
                            z += 9*m - 1 - s(-1-prev) + c - s(t)
                            assert m and z >= 0 and (m < 14 or z >= 100)
                        if z >= 100:
                            break
                    assert z >= 100, (m, c, p, i, x)
    print("local starts", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    short()
    long_and_return()
    local()
