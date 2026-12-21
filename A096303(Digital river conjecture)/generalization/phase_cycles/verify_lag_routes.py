"""Recompute the local bounds and all three paths in the octal lag proof.

All decisions use integers. The 64-step search uses comparison phases,
direct digit sums and the maximum over a residue progression. It does
not access the Lean word envelopes.
"""
from bisect import bisect_left
from functools import lru_cache
from itertools import accumulate
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "classification/lean/Classification"
LAG = ROOT / "Lag"
DIG = [sum(map(int, oct(x)[2:])) for x in range(1 << 18)]
S = sum(5**j * 6**(7-j) for j in range(8))
DATA = (ROOT/"OctalCellData.lean").read_text(encoding="utf-8")
PRICES = int(re.findall(r"0x[0-9a-f]+", DATA)[-1], 16)


def fee(z):
    return (PRICES >> (20*(z//33))) % 2**20


def weight(h, x):
    return 5**DIG[x] * 6**(7*h-DIG[x])


def totals(h):
    return [0, *accumulate(weight(h, x) for x in range(min(8**h, 32768)))]


def rows(source, name):
    raw = (LAG/source).read_text(encoding="utf-8").split("def "+name+" : ")[1]
    return [tuple(map(int, r.split(","))) for r in
            re.findall(r"\(([\d,]+)\)", raw.split("[")[1].split("]")[0])]


def short_checks():
    for n, floor, peak, end in [(3584, 3584, 28672, 28672),
                                 (8192, 28672, 65606, 65600),
                                 (512, 64, 4096, 4096)]:
        for p in (3, 5, 6):
            x = floor
            for t in range(n):
                z = max(x, floor)
                z -= (z-t+2-p) % 7
                if x > peak:
                    raise ArithmeticError((t, x))
                x = max(z+DIG[z], z-z%512+42)+3-DIG[t]
                p = 2*p % 7
            if x > end:
                raise ArithmeticError((n, x))


@lru_cache(None)
def word(h, c):
    out = 0
    for p in (3, 5, 6):
        x = h
        for i in range(64):
            v = x-(x-i+c-1-p) % 7
            top = max(u+DIG[u] for u in range(v, max(-1, v-29), -7))
            x = max(64, top+c-DIG[i])
            if x >= 4096:
                return 4096
            p = 2*p % 7
        out = max(x, out)
    return out

CLOCK = [10020*S**2*w for w in totals(5)]
SPACE = [10**6*w for w in totals(7)]


def search(m):
    start, end = 7*8**(m-4), 56*8**(m-4)
    finish = 7*8**(m-2)
    # Keep the largest prepaid time credit at each spatial boundary.
    seen = {start: (0, [])}
    for _ in range(30):
        best = None
        updates = {}
        for y in range(start+1, end):
            if y-1 in seen:
                credit, path = seen[y-1]
                score = credit-SPACE[y-1]
                if best is None or score > best:
                    best, prefix = score, path
            z = min(finish, bisect_left(CLOCK, best+SPACE[y])-1)
            u, h = z, 64
            value, arg = CLOCK[z], (z, h)
            while u < finish:
                h = word(h, 3+DIG[y]-DIG[u])
                if h >= 4096:
                    break
                u += 1
                score = CLOCK[u]-fee(h)*weight(7, y)
                if score > value:
                    value, arg = score, (u, h)
                if u == finish:
                    return prefix+[(y, u, z, h)]
            if z == finish:
                return prefix+[(y, z, z, 64)]
            if y not in seen or seen[y][0] < value:
                updates[y] = value, prefix+[(y, arg[0], z, arg[1])]
        if not updates:
            break
        seen.update(updates)
    raise ArithmeticError("no path")


def jumps():
    pairs = {}
    for m in (5, 6):
        a = rows("Jumps.lean", "path"+str(m))
        if a != search(m):
            raise ArithmeticError(("search mismatch", m))
        p, q, v = 7*8**(m-4), 0, 64
        for y, u, z, h in a:
            if not (p < y < 4096 and q <= z <= u < 32768 and v < 4096):
                raise ArithmeticError((p, q, v, y, u, z, h))
            if CLOCK[z]-CLOCK[q]+fee(v)*weight(7, p) >= SPACE[y]-SPACE[p]:
                raise ArithmeticError("price")
            x = 64
            for t in range(z, u):
                c = 3+DIG[y]-DIG[t]
                pairs[x, c+28] = word(x, c)
                x = word(x, c)
            if x != h:
                raise ArithmeticError("word end")
            p, q, v = y, u, h
        if q*64 != 7*8**m or p*4096+v > 56*8**m:
            raise ArithmeticError("final height")
        print("order", m, "jumps", len(a), "words", sum(u-z for _, u, z, _ in a))
    indices = {(11*x+b) % 801 for x, b in pairs}
    if len(indices) != len(pairs):
        raise ArithmeticError("slot collision")
    table = sum((x*2**18+b*2**12+y) << (30*((11*x+b) % 801))
                for (x, b), y in pairs.items())
    if hex(table) not in (LAG/"Dictionary.lean").read_text(encoding="utf-8"):
        raise ArithmeticError("dictionary")
    print(len(pairs), "distinct local words")

def shared_route():
    a = rows("Route.lean", "route")
    x, t = 56, 0
    clock, space = totals(4), totals(6)
    for y, u, z in a:
        if not (x < y <= 440 and t <= z < u <= 3584):
            raise ArithmeticError("range")
        left = 10020*(clock[z]-clock[t])*S**2
        right = space[y]-space[x]
        if left >= 989000*right:
            raise ArithmeticError("trim")
        if left*S**2+10**6*weight(8, x*64) >= 10**6*right*S**2:
            raise ArithmeticError("one cell")
        if any(DIG[q] < DIG[y]+2 for q in range(z, u)):
            raise ArithmeticError("clock weight")
        x, t = y, u
    if (x, t) != (440, 3584):
        raise ArithmeticError("last cut")
    print("orders 7 through 69,", len(a), "shared jumps")


if __name__ == "__main__":
    short_checks()
    jumps()
    shared_route()
