"""Independent checks for the first signed decimal seed.

The main calculation uses signed integers and sets. The secondary calculation
uses ordered lists to reproduce the checkpoints in the Lean source files.
"""
from itertools import accumulate, groupby
from pathlib import Path
import re


def s(x):
    return sum(map(int, str(x)))


def reverse():
    totals = list(accumulate((x + s(x) for x in range(13527)), max))
    v = 13526
    for j in reversed(range(10000)):
        v = max(10100, totals[v] + 1 - s(j))
        assert v <= 13526
    print("reverse end", v)


def checkpoints():
    source = Path(__file__).resolve().parents[1] / "classification" / "lean"
    source = source / "Classification" / "Decimal" / "PairCycle" / "Sync"
    rows = {}
    for file in (source / "SeedRows.lean", *source.glob("SeedPart*.lean")):
        text = file.read_text(encoding="utf-8")
        for clock, values in re.findall(r"def row(\d+) : List Nat := \[([^\]]*)\]", text):
            assert int(clock) not in rows
            rows[int(clock)] = [int(x) - 5000 for x in values.split(",")]
    return rows


def tick(y, t):
    return y + (s(y) if y >= 0 else 9998 - s(-1-y)) + 1 - s(t-1)


def main():
    reverse()
    states = [y for y in range(-4999, 13527) if (y - 10950 + 3) % 9 == 3]
    assert len(states) == 2059
    pool = set(states)
    rows = checkpoints()
    print("initial", len(states), "checkpoints", len(rows))
    for t in range(10950, 6849, -1):
        assert len(pool) > 1
        pool = {tick(y, t) for y in pool}
        assert all((y - t + 1 + 3) % 9 == (3 if t % 2 else 6) for y in pool)
        states = [z for z, _ in groupby(tick(y, t) for y in states)]
        assert set(states) == pool
        if t-1 in rows:
            assert states == rows.pop(t-1)
        if t-1 in (10900, 10000, 8500, 6850, 6849):
            print(t-1, len(pool), min(pool), max(pool))
    assert not rows and pool == {9993}
    y = 9993
    for t in reversed(range(1, 6850)):
        y = tick(y, t)
    print("common value at zero", y)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
