"""Regenerate all six integer witnesses for the octal gate.
Run without flags to compare with Lean. --print also emits the packed words.
"""
from fractions import Fraction
from pathlib import Path
import re
import sys

LEAN = Path(__file__).resolve().parents[2] / "classification/lean/Classification/OctalCellData.lean"
SIZE, CLOCK, CAP = 4096, 64, 1_000_000
R = Fraction(5, 6)
L = sum(R**j for j in range(8))


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def digits(x):
    return sum(map(int, oct(x)[2:]))


def pack(values, bits):
    require(all(0 <= v < 2**bits for v in values), "field overflow")
    return sum(v << (bits*i) for i, v in enumerate(values))


def envelope(stride):
    answer = []
    for x in range(SIZE):
        answer.append(max(x+digits(x), answer[x-stride] if x >= stride else 0))
    return answer


def schedule(a, width, free, full):
    half = [int(5000*R**(a+42-k)) for k in range(88)]
    require(half[74] >= CAP, "high price")
    best = [CAP]*(SIZE+1)
    phases = [1, 2, 4] if a == 1 else [3, 5, 6]

    def follow(x, t, coefficient, paid, ceiling):
        # Run on the forward clock using the actual signed coefficient.
        for i in range(t, CLOCK):
            v = coefficient-digits(i)
            x = ceiling[x]+v
            if x < 0:
                return
            if x >= SIZE:
                best[SIZE] = min(best[SIZE], paid+half[41+v])
                return
            paid += 2*half[41+v]
            if paid >= CAP:
                return
        best[x] = min(best[x], paid)

    for t in range(65):
        for b in range(-27, 47):
            follow(88, t, b, 0, free)
    fees = []
    for j in range(128):
        low = j*width
        price = min(best[low:], default=CAP)
        fees.append(price)
        if price >= CAP:
            continue
        high = min(SIZE-1, low+width-1)
        for b in range(-27, 47):
            for p in phases:
                x = high-(high+b-1-p) % 7
                follow(x, 0, b, price, full)
    require(best[-1] == CAP, ("cell cost", a))
    require(fees[127] == CAP and fees == sorted(fees), ("order", a))
    print("coefficient", a+1, "width", width, "active levels", len(set(fees))-1)
    return pack(half, 25), pack(fees, 20)


def main():
    free, full = envelope(1), envelope(7)
    words = [pack([v-x for x, v in enumerate(g)], 5) for g in (free, full)]
    w1, f1 = schedule(1, 65, free, full)
    w2, f2 = schedule(2, 33, free, full)
    words.extend([w1, w2, f1, f2])
    actual = [int(z, 16) for z in re.findall(r"0x[0-9a-f]+", LEAN.read_text(encoding="utf-8"))]
    require(words == actual, "Lean witness mismatch")
    if "--print" in sys.argv:
        for w in words:
            print(hex(w))
    require(5**64*CAP <= 10*6**64 and 2*5**4 <= 6**4, "skipped cells")
    require(300 <= L**4 and L > 4, "mass induction")
    cost = CAP/L**4 + 10020*(L**3 + R/L**4)
    require(cost < 990000, "deadline")
    print("all six witnesses match, normalized ceiling", float(cost), "< 990000")


if __name__ == "__main__":
    main()
