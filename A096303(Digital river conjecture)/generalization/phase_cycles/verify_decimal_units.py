"""Independent finite comparisons in the global decimal unit proof.

The reverse ceilings use exhaustive maxima. Lower comparisons minimize
over all relevant inputs, and the lag calculation uses a running maximum
for each of the nine residues, without a digit-block shortcut.
"""
PHASES = (1, 2, 4, 5, 7, 8)
F = [x + sum(map(int, str(x))) for x in range(20001)]


def lower(c, start, q, stop, target):
    floor = 0
    for t in range(start, stop + 1):
        if floor >= target:
            return t
        z = floor + (t + 1 - c - q - floor) % 9
        floor = min(F[z:F[z]+1:9]) + c - (F[t] - t)
        assert floor >= 0
        q = 2 * q % 9
    raise AssertionError((c, start, q))


def lag_endpoints():
    maxima = []
    best = [0] * 9
    for x in range(10000):
        best[x % 9] = max(best[x % 9], F[x])
        maxima.append(best.copy())
    for phase in PHASES:
        bound, q = 240, phase
        for i in range(10000):
            cap = min(i - 2, max(240, bound))
            r = (i - 1 - q) % 9
            score = maxima[cap][r] if r <= cap else 0
            bound = max(0, score + 2 - (F[i] - i))
            q = 2 * q % 9
        assert bound <= 240
        yield bound


def ceilings():
    first = 2
    for last, v, s in [(3, 32, 11), (6, 62, 14), (12, 108, 18), (23, 214, 19),
                       (45, 408, 21), (79, 714, 24), (149, 1344, 27)]:
        assert max(F[:v+1]) <= v + 12
        assert max(F[x] - x for x in range(v + 1)) <= s
        for m in range(first, last + 1):
            assert 9*m <= v < 10**m
            assert v + 2*s + 1 < 2*(9*m+10)
        first = last + 1
    assert first == 150


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print("lag", list(lag_endpoints()))
    print("five", [lower(5, 2, q, 1352, 10000) for q in PHASES])
    for i in range(3):
        print("six", i, [lower(6, i, q, 102, 1000) for q in PHASES])
    ceilings()
    print("all seven reverse ceilings checked")
