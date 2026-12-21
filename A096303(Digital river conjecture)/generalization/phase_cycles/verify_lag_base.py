"""Regenerate the 512-clock lag certificate. Run with --print for Lean rows."""
from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().parents[1] / "classification/lean/Classification/Lag/Base.lean"


def digit(x):
    return sum(map(int, oct(x)[2:]))


def cap(i):
    return 512*((i+61)//64)


def table():
    # Only the last row uses the physical label. The preceding rows
    # contain the exact inverse images after imposing the clock caps.
    digits = list(map(digit, range(4096)))
    bad = {x for x in range(3585, 4096) if (x-512+3) % 7 in (3, 5, 6)}
    rows = []
    minimum = min(bad)
    trials = 0
    for i in reversed(range(513)):
        if not bad:
            break
        lo = min(bad)
        hi = max(bad)+1
        mask = sum(1 << (x-lo) for x in bad)
        rows.append(f"  ⟨{lo},{hi},0x{mask:x}⟩")
        minimum = min(minimum, lo)
        if i:
            trials += max(0, min(hi+17, cap(i-1))-max(0, lo-32))
            bad = {x for x in range(cap(i-1))
                   if x+digits[x]+4-digits[i-1] in bad}
    if minimum <= 1024 or len(rows) != 215 or bad:
        raise ArithmeticError((minimum, len(rows), len(bad)))
    return ",\n".join(reversed(rows)), minimum, trials


def forward():
    # Independent forward propagation of all eligible starts at all clocks.
    d = list(map(digit, range(4096)))
    live = set()
    for i in range(513):
        live.update(x for x in range(1025) if (x-i+3) % 7 in (3, 5, 6))
        live = {x for x in live if 0 <= x < cap(i)}
        if i < 512:
            live = {x+d[x]+4-d[i] for x in live}
    if max(live) > 3584:
        raise ArithmeticError(max(live))
    return max(live)


if __name__ == "__main__":
    rows, minimum, trials = table()
    if "--print" in sys.argv:
        print(rows)
    elif rows not in SOURCE.read_text(encoding="utf-8"):
        raise ArithmeticError("unexpected Lean table")
    print("minimum excluded input", minimum, "local tests", trials)
    print("largest final height for inputs through 1024", forward())
