"""Regenerate finite octal delay paths and independently check the Lean data."""
from itertools import accumulate
from pathlib import Path
from re import findall
from bisect import bisect_left

SOURCE = Path(__file__).resolve().parents[2] / "classification/lean/Classification/OctalGridRoute.lean"
D = 6**7
S = sum(5**i * 6**(7-i) for i in range(8))
DIG = [sum(map(int, oct(i)[2:])) for i in range(32768)]
MASS = [0, *accumulate(5**s * 6**(35-s) for s in DIG)]


def route(first, finish, end=4096, gain=201):
    # Each round keeps the latest time at each position. Use a
    # slightly weaker mass ratio, gain/200, for the search.
    seen = {first: (0, [])}
    while True:
        best = None
        updates = {}
        for y in range(first+1, end+1):
            if y-1 in seen:
                t, path = seen[y-1]
                score = 200*MASS[t] - gain*MASS[y-1]
                if best is None or score > best:
                    best, prefix, start = score, path, t
            if best is None:
                continue
            cap = (best + gain*MASS[y] - 1)//200
            z = min(finish, bisect_left(MASS, cap+1)-1)
            u = z
            if z < finish and DIG[z] >= DIG[y]+1:
                u += 1
                while u < finish and DIG[u] >= DIG[y]+2:
                    u += 1
            if y in seen and seen[y][0] >= u:
                continue
            if u > z:
                z = next((i for i in range(u-1, start-1, -1) if DIG[i] <= DIG[y]+1), start)
                if DIG[z] < DIG[y]+1:
                    z += 1
            moves = prefix+[(y, u, z)]
            if u == finish:
                return moves
            updates[y] = (u, moves)
        if not updates:
            raise ArithmeticError("no route")
        seen.update(updates)


def verify(first, finish, name, source=SOURCE, end=4096, gain=201):
    data = source.read_text(encoding="utf-8").split("def "+name+" : Rows := [")[1].split("]")[0]
    rows = [tuple(map(int, xyz)) for xyz in findall(r"\((\d+),(\d+),(\d+)\)", data)]
    x, t = first, 0
    margins = []
    for y, u, z in rows:
        lhs = 10020*((MASS[z]-MASS[t])*S**12+D**17)
        rhs = 989000*S**9*D**3*(MASS[y]-MASS[x])
        if not (0 <= x < y < 32768 and 0 <= t <= z < 32768 and z <= u <= 32768 and lhs < rhs):
            raise ArithmeticError((x,t,y,u,z))
        if u > z and (DIG[z] < DIG[y]+1 or any(DIG[i] < DIG[y]+2 for i in range(z+1,u))):
            raise ArithmeticError(("digit bound", y,z,u))
        x, t = y, u
        margins.append((rhs-lhs)/rhs)
    if (x,t) != finish:
        raise ArithmeticError((x,t))
    candidate = route(first, finish[1], end, gain)
    if candidate != rows:
        raise ArithmeticError(("route differs", candidate))
    print(name, len(rows), "arrows", "minimum relative slack", min(margins))


if __name__ == "__main__":
    verify(0, (4096,32768), "shortRoute")
    verify(448, (4082,4097), "highRoute")
    verify(448, (3439,4097), "extraRoute", SOURCE.with_name("OctalShortEntry.lean"), 3583)
    verify(448, (1728,3584), "lagRoute", SOURCE.with_name("OctalLagPeak.lean"), 2047, 202)
