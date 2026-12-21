"""Check the decimal three-borrow construction by exact integer arithmetic.

The window uses signed heights and direct forward trajectories. The
terminal check computes all six residual paths, using the actual low
decimal field at the smallest permitted scale l=5.
"""
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "classification/lean/Classification/Decimal"
ROWS = [
    # t, w, three (remaining clocks, negative residual) pairs,
    # final residual on entry, residual at carry, post-carry steps
    (672,  0, [(641, -4), (588, -16), (582, -8)], 353, 10012, 326),
    (742,  3, [(692, -7), (675,  -1), (663, -8)], 353, 11277, 299),
    (744, 10, [(694, -5), (679,  -3), (669, -5)], 353, 11361, 297),
    (746, 16, [(713, -1), (686, -17), (678, -14)], 344, 11323, 294),
    (747,  3, [(697,-13), (679, -15), (675, -2)], 362, 11436, 295),
    (762,  6, [(738, -5), (689, -6), (684, -2)], 362, 11464, 292),
]


def s(n):
    if n < 0:
        raise ArithmeticError(n)
    return sum(map(int, str(n)))


def window():
    counts = Counter()
    checkpoints = {32: set(), 256: set(), 1000: set(), 5000: set()}
    digits = [s(i) for i in range(10000)]
    for q in range(-325, 45):
        if (q+1) % 3 == 0:
            continue
        v = q
        for i in range(10000):
            if i in checkpoints:
                checkpoints[i].add(v+10000)
            v += digits[v+10000] - 1 if v < 0 else digits[v]
            v += 2-digits[i]
            if v < -10000:
                raise ArithmeticError("left exit")
            if v >= 10000:
                counts[9999-i, v-10000] += 1
                break
    if set(counts) != {(t, w) for t, w, *_ in ROWS} or sum(counts.values()) != 246:
        raise ArithmeticError(counts)
    source = (ROOT/"WindowCheck.lean").read_text(encoding="utf-8")
    for time, values in checkpoints.items():
        field = source.split(f"def at{time} : List Nat :=")[1].split("]")[0]
        if sorted(values) != list(map(int, re.findall(r"\d+", field))):
            raise ArithmeticError(("checkpoint", time))
    print("window", sum(counts.values()), "units", sorted(counts.items()))


def finish():
    W = 9*10**5
    for t, w, expected, entry, carry, steps in ROWS:
        m = t-1
        z = 206-3-w-s(w)-s(t)
        start = z
        for j, (weight, bump) in enumerate([(1, 160), (3, 68), (7, 378)]):
            while z >= 0 and m:
                m -= 1
                z += s(z)+weight-2-s(m)
            if (m, z) != expected[j]:
                raise ArithmeticError((t, m, z))
            m -= 1
            z += bump+weight-3-s(-1-z)-s(m)
        if z != entry:
            raise ArithmeticError((z, entry))
        u = m
        v = z
        # Position is now the fixed prefix A plus v.
        while m:
            m -= 1
            v += W-2+s(v)-2-s(m)
        if v != u*W+carry:
            raise ArithmeticError((t, v))
        for _ in range(steps):
            v += W-2+s(v)+2*W-45
        if v != 1559*W+8893:
            raise ArithmeticError((t, v))
        test = f"test {t} {w} {start} {steps}=true"
        if test not in (ROOT/"Check.lean").read_text(encoding="utf-8"):
            raise ArithmeticError(test)
        print("mark", t, w, "remaining", u, "extra", steps, "target", divmod(v, W))


if __name__ == "__main__":
    window()
    finish()
