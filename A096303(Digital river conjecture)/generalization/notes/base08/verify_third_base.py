"""Regenerate the 512-clock coefficient-one certificate. Run with --print for Lean rows."""
from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().parents[2] / "classification/lean/Classification/Third/Base.lean"


def digit(x):
    return sum(map(int, oct(x)[2:]))


def cap(i):
    return 64*((i+63)//64)


def table():
    # Only the last row uses the physical label. The preceding rows
    # contain the exact inverse images after imposing the clock caps.
    digits = list(map(digit, range(512)))
    bad = {x for x in range(141, 512) if (x-512) % 7 in (1, 2, 4)}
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
            trials += max(0, min(hi+20, cap(i-1))-max(0, lo-22))
            bad = {x for x in range(cap(i-1))
                   if x+digits[x]+1-digits[i-1] in bad}
    if minimum <= 140 or len(rows) != 219 or bad:
        raise ArithmeticError((minimum, len(rows), len(bad)))
    return ",\n".join(reversed(rows)), minimum, trials


def forward():
    # Independent forward propagation of all eligible starts at all clocks.
    d = list(map(digit, range(512)))
    live = set()
    for i in range(513):
        live.update(x for x in range(141) if (x-i) % 7 in (1, 2, 4))
        live = {x for x in live if 0 <= x < cap(i)}
        if i < 512:
            live = {x+d[x]+1-d[i] for x in live}
    if max(live) > 140:
        raise ArithmeticError(max(live))
    return max(live)


def tail():
    # Independent residue maxima for the coefficient-zero suffix.
    digits = list(map(digit, range(4096)))
    envelope = []
    for z in range(4096):
        envelope.append(max(z+digits[z], envelope[z-7] if z >= 7 else 0))
    ends = []
    for p in (1, 2, 4):
        x = 140
        for t in range(3584):
            z = max(140, x)
            if z > 1200:
                raise ArithmeticError(("tail peak", t, z))
            z -= (z-t-1-p) % 7
            x = max(0, envelope[z]-digits[t])
            p = 2*p % 7
        ends.append(x)
    if max(ends) > 140:
        raise ArithmeticError(ends)
    return ends


if __name__ == "__main__":
    rows, minimum, trials = table()
    if "--print" in sys.argv:
        print(rows)
    elif rows not in SOURCE.read_text(encoding="utf-8"):
        raise ArithmeticError("unexpected Lean table")
    print("minimum excluded input", minimum, "local tests", trials)
    print("largest final height for inputs through 140", forward())
    print("last 3584 steps", tail())
