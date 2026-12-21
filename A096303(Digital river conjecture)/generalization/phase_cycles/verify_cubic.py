"""Rebuild the price certificate and check the fifty octal grid moves.

The generator uses forward time, the comparison phases, and exact paths
from every allowed start. Lean first tries a residue upper envelope.
"""
from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
import re

DIR = Path(__file__).resolve().parents[1] / "classification/lean/Classification/Cubic"
B, M, H, WIDTH, GOAL = 4096, 512, 56, 128, 1490000
R = Fraction(7, 8)
DIG = [sum(map(int, oct(x)[2:])) for x in range(32768)]
HALF = {v: int(5000*R**(3-v)) for v in range(-48, 67)}
MOVE = [x+DIG[x] for x in range(B)]


def pack(values, bits):
    if not all(0 <= x < 2**bits for x in values):
        raise ArithmeticError("field size")
    return sum(x << (j*bits) for j, x in enumerate(values))


def generate():
    cost = [GOAL]*(B+1)
    cost[28] = 0

    def run(x, i, c, credit):
        for t in range(i, M):
            v = c-DIG[t]
            x = MOVE[x]+v
            if x < 0:
                return
            credit += HALF[v]
            if credit >= GOAL:
                return
            if x >= B:
                raise ArithmeticError(("cheap crossing", t, c, credit))
            credit += HALF[v]
        if credit < cost[x]:
            cost[x] = credit

    for t in range(M):
        for c in range(-27, 67):
            v = c-DIG[t]
            if HALF[v] >= GOAL:
                continue
            for x in range(H+v+1):
                if (x+c-t-2) % 7 in (1, 2, 4):
                    run(x, t+1, c, HALF[v])
    fees = []
    for j in range(B//WIDTH):
        credit = min(cost[j*WIDTH:])
        fees.append(credit)
        if credit < GOAL:
            for x in range(j*WIDTH, (j+1)*WIDTH):
                for c in range(-27, 67):
                    if (x+c-1) % 7 in (1, 2, 4):
                        run(x, 0, c, credit)
    if fees != sorted(fees) or HALF[46] < GOAL:
        raise ArithmeticError("fee monotonicity")
    data = (DIR/"Data.lean").read_text(encoding="utf-8")
    actual = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", data)]
    if actual != [pack(HALF.values(), 25), pack(fees, 21)]:
        raise ArithmeticError(("table mismatch", fees))
    print("exact reconstruction:", len(fees), "fees,", len(HALF), "half-prices")


def find_route(mass, den):
    # Keep the latest reachable clock for each spatial boundary.
    # The search uses a slightly smaller factor and subtracts 1e-8
    # in unscaled digit mass. The proof uses the exact tests below.
    seen = {40: (0, [])}
    for _ in range(100):
        best = None
        updates = {}
        for y in range(41, 4096):
            if y-1 in seen:
                t, path = seen[y-1]
                score = 1000*mass[t]-1018*mass[y-1]
                if best is None or score > best:
                    best, prefix = score, path
            target = (best+1018*mass[y])*100000-den**5
            z = min(8193, bisect_left(mass, (target+10**8-1)//10**8)-1)
            u = z
            if u < 8193 and DIG[u] >= DIG[y]+2:
                u += 1
                while u < 8193 and DIG[u] >= DIG[y]+3:
                    u += 1
            trial = prefix+[[y, u, z]]
            if y-1 in seen:
                t, path = seen[y-1]
                v = t//8
                if DIG[v] == DIG[y-1]+1 and 8*(v+1) > u:
                    u = 8*(v+1)
                    trial = path+[[y, u, 0]]
            if u >= 8193:
                return trial
            if y not in seen or seen[y][0] < u:
                updates[y] = u, trial
        if not updates:
            break
        seen.update(updates)
    raise ArithmeticError("no route")


def route():
    src = (DIR/"Route.lean").read_text(encoding="utf-8")
    section = src.split("def route : Rows := [")[1].split("]")[0]
    first = list(map(int, re.search(r"initial : massTest (\d+) (\d+) (\d+) (\d+) (\d+)", src).groups()))
    x, t = first[:2]
    if (x, t) != (40, 0):
        raise ArithmeticError("start")
    rows = [first[2:]]+[list(map(int, row)) for row in re.findall(r"\((\d+),(\d+),(\d+)\)", section)]
    den = 8**7
    s = sum(7**i * 8**(7-i) for i in range(8))
    mass = [0, *accumulate(7**d*8**(35-d) for d in DIG)]
    if find_route(mass, den) != rows:
        raise ArithmeticError("grid reconstruction")
    margins = []
    for y, u, z in rows:
        if not x < y <= 4096 or not t <= u < 32768:
            raise ArithmeticError((x, t, y, u))
        if not z:
            v = u//8-1
            if y != x+1 or u % 8 or not 0 <= 8*v <= t or DIG[v] != DIG[x]+1:
                raise ArithmeticError(("translation", x, t, y, u))
        else:
            if not t <= z < 32768:
                raise ArithmeticError(("time", z))
            left = 10004*((mass[z]-mass[t])*s**12+den**17)
            right = (GOAL*994//1000)*s**9*den**3*(mass[y]-mass[x])
            if left >= right:
                raise ArithmeticError(("price", x, t, y, u, z))
            if z < u and (DIG[z] < DIG[y]+2 or any(d < DIG[y]+3 for d in DIG[z+1:u])):
                raise ArithmeticError(("remaining clocks", z, u))
            margins.append(Fraction(right-left, right))
        x, t = y, u
    if (x, t) != (3986, 8193):
        raise ArithmeticError(("endpoint", x, t))
    print(len(margins), "price steps,", len(rows)-len(margins), "translations")
    print("minimum relative slack", float(min(margins)))


if __name__ == "__main__":
    route()
    generate()
