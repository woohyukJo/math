"""Check the three upper comparisons for decimal phases 3 and 6.

For every ceiling use prefix maxima of x+s(x) indexed by the residue of x.
A missing input discards the current portion. A fresh start remains available
at the next clock, with the same floor of 240.
"""


def digits(x):
    return sum(map(int, str(x)))


def maxima():
    best = [None] * 9
    rows = []
    for x in range(1323):
        value = x + digits(x)
        best[x % 9] = max(best[x % 9] or 0, value)
        rows.append(best.copy())
    return rows


def run(p, c, d, table):
    end = peak = 240
    for i in range(10000):
        ceiling = max(240, end)
        if c == 1 and i % 10 == 2:
            ceiling = min(ceiling, i - 1)
        residue = (i + 1 + d - c + (p if i % 2 == 0 else -p)) % 9
        score = table[ceiling][residue]
        end = 0 if score is None else max(0, score + c - d - digits(i))
        peak = max(peak, end)
        assert peak <= 1322
    assert end <= 232
    print((p, c, d), "peak", peak, "raw end", end)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    table = maxima()
    for params in ((3, 0, 0), (6, 0, 1), (3, 1, 0)):
        run(*params, table)
