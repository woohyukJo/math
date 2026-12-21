"""Recompute decimal prices, entry bounds and the two 10000-clock scans.

The price calculation uses a forward clock and the comparison residues,
while Lean uses reverse clock indices and the physical residues.
"""
from fractions import Fraction
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "classification/lean/Classification/Decimal"
B, WIDTH, GOAL = 10000, 24, 2108000
PHASES = (1, 2, 4, 5, 7, 8)
DIG = [sum(map(int, str(x))) for x in range(2*B)]
R = Fraction(7, 8)
HALF = {v: int(5000*R**(5-v)) for v in range(-53, 69)}
F = []
for x in range(2*B):
    F.append(max(x+DIG[x], F[x-9] if x >= 9 else 0))


def pack(values, bits):
    if not all(0 <= x < 2**bits for x in values):
        raise ArithmeticError("field width")
    return sum(x << (j*bits) for j, x in enumerate(values))


def prices():
    need = [GOAL]*(B+1)
    need[36] = 0

    def follow(top, start, b, p, credit):
        x = top-(top+b-start-1-p) % 9
        if x < 0:
            return
        for i in range(start, 100):
            v = b-DIG[i]
            x = F[x]+v
            credit += HALF[v]
            if credit >= GOAL or x < 0:
                return
            if x >= B:
                raise ArithmeticError(("cheap crossing", top, start, b, p, credit))
            credit += HALF[v]
        need[x] = min(need[x], credit)

    for t in range(100):
        for b in range(-35, 69):
            v = b-DIG[t]
            if HALF[v] >= GOAL:
                continue
            for p in PHASES:
                follow(72+v, t+1, b, p, HALF[v])
    fees = []
    for j in range(0, B, WIDTH):
        price = min(need[j:])
        fees.append(price)
        if price >= GOAL:
            continue
        for b in range(-35, 69):
            for p in PHASES:
                follow(min(B-1, j+WIDTH-1), 0, b, p, price)
    if fees != sorted(fees) or fees[-1] != GOAL or HALF[51] < GOAL:
        raise ArithmeticError("schedule")
    raw = (ROOT/"Cell/Data.lean").read_text(encoding="utf-8")
    found = [int(s, 16) for s in re.findall(r"0x[0-9a-f]+", raw)]
    expected = [pack([F[x]-x for x in range(B)], 6),
                pack(HALF.values(), 25), pack(fees, 22)]
    if expected != found:
        raise ArithmeticError("Lean data mismatch")
    print(len(fees), "bins,", len(set(fees))-1, "distinct credits below the fee")


def delay():
    L = sum(R**d for d in range(10))
    if GOAL*R**187 > 2 or 2*R**10 > 1:
        raise ArithmeticError("skip")
    for c in (2, 3, 4):
        left = GOAL*(Fraction(999, 1000)-1/L**2)
        right = 10004*R**(5-c)*L**3*(1+R/L**2)
        if left <= right:
            raise ArithmeticError(("delay", c))
        print("coefficient", c, "price / clock", float(left/right))


def scan(c, peak, stop):
    ends = []
    for p in PHASES:
        x = 240
        for t in range(B):
            if x > peak:
                raise ArithmeticError((c, t, x))
            z = max(240, x)
            z -= (z+c-t-1-p) % 9
            x = max(0, F[z]+c-DIG[t])
            p = p*2 % 9
        if x > stop:
            raise ArithmeticError(("endpoint", c, x))
        ends.append(x)
    print("coefficient", c, "endpoints", ends)


if __name__ == "__main__":
    prices()
    delay()
    scan(1, 1322, 232)
    scan(2, 19999, 10000)
