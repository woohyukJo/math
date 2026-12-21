"""Regenerate the coefficient-four prices and audit the 64-step transitions.

Use the forward clock and the comparison phases. Lean uses the reverse
clock and the physical phase. The check below considers every bin, even
when a bin can be merged with its neighbour.
"""
from fractions import Fraction
from pathlib import Path
import re
import sys

SOURCE = Path(__file__).resolve().parents[1] / "classification/lean/Classification/Quartic/Data.lean"
R = Fraction(13, 14)
L = sum(R**j for j in range(8))
B, CAP, WIDTH = 4096, 2180000, 15
PHASES = (3, 5, 6)
S = [sum(map(int, oct(i)[2:])) for i in range(B)]
HALF = {v: int(5000*R**(4-v)) for v in range(-41,101)}
ENVELOPE = []
for i in range(B):
    ENVELOPE.append(max(i+S[i], ENVELOPE[i-7] if i >= 7 else 0))


def pack(data, bits):
    if not all(0 <= x < 2**bits for x in data):
        raise ArithmeticError("unexpected field size")
    return sum(v << (i*bits) for i,v in enumerate(data))


def run(top, start, b, phase, price):
    y = top-(top+b-start-1-phase) % 7
    if y < 0:
        return 0, CAP
    for i in range(start,64):
        v = b-S[i]
        y = ENVELOPE[y]+v
        if y < 0:
            return 0, CAP
        if y >= B:
            return B, min(CAP, price+HALF[v])
        price += 2*HALF[v]
        if price >= CAP:
            return 0, CAP
    return y, price


def generate():
    cost = [CAP]*(B+1)
    cost[28] = 0
    for t in range(64):
        for v in range(-27-S[t],87):
            for p in PHASES:
                y, price = run(56+v, t+1, v+S[t], p, HALF[v])
                cost[y] = min(cost[y], price)
    fees = []
    for j in range(275):
        floor = min(cost[j*WIDTH:], default=CAP)
        fees.append(floor)
        if floor == CAP:
            continue
        top = min(B-1,(j+1)*WIDTH-1)
        for b in range(-27,101):
            for p in PHASES:
                y, price = run(top, 0, b, p, floor)
                cost[y] = min(cost[y], price)
    if cost[B] != CAP or fees != sorted(fees):
        raise ArithmeticError("terminal charge")
    return fees


def main():
    fees = generate()
    actual = [int(x,16) for x in re.findall(r"0x[0-9a-f]+", SOURCE.read_text(encoding="utf-8"))]
    words = [pack(list(HALF.values()),24), pack(fees,22)]
    if actual != words:
        raise ArithmeticError("Lean data mismatch")
    if "--print" in sys.argv:
        for w in words:
            print(hex(w))
    if HALF[87] < CAP or R**192*CAP > 2 or 2*R**10 > 1:
        raise ArithmeticError("large overshoots")
    price = Fraction(997,1000)*CAP*(R**6+R**7-R**6/L)
    clock = 10004*L**3
    if price <= clock:
        raise ArithmeticError("insufficient price")
    print(len(fees), "bins,", len(set(fees))-1, "active price levels")
    print("price / clock", float(price/clock))


if __name__ == "__main__":
    main()
