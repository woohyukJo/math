"""Reconstruct Six.Cell.Data from scratch. Lean checks the inequalities independently."""

from pathlib import Path
import re

SIZE, WIDTH, PRICE = 1296, 8, 407000
TABLE = (Path(__file__).resolve().parents[2] /
         "classification/lean/Classification/Six/Cell/Data.lean")


def digits(x):
    total = 0
    while x:
        x, d = divmod(x, 6)
        total += d
    return total


# At the next clock only the residue modulo five needs to be retained.
upper = [max(t + digits(t) for t in range(x, -1, -5)) for x in range(SIZE)]
rates = [5000 * 4**49 * 5**k // (5**49 * 4**k) for k in range(79)]


def schedule():
    bins = SIZE // WIDTH
    fee = [10**10] * (bins + 1)
    fee[0] = 0

    def send(x, length, b, cost):
        for n in reversed(range(length)):
            k = b + digits(n)
            x = upper[x] + k - 45
            if x < 0:
                return
            if x >= SIZE:
                fee[-1] = min(fee[-1], cost + rates[k])
                return
            cost += 2 * rates[k]
        fee[x // WIDTH] = min(fee[x // WIDTH], cost)

    # A partial block starts after the step that entered the cell.
    for n in range(36):
        for b in range(69):
            k = b + digits(n)
            if 5 <= k < 69:
                for q in ((1, 4) if n % 2 else (2, 3)):
                    x = k - 5
                    residue = (36 - n + 1 - b - q) % 5
                    send(max(0, x - (x - residue) % 5), n, b, rates[k])

    # Monotonicity allows suffix minima. Only higher bins need relaxation.
    for j in range(bins):
        cost = min(fee[j:-1])
        top = (j + 1) * WIDTH - 1
        for b in range(69):
            for q in (2, 3):
                send(top - (top + b + q - 1) % 5, 36, b, cost)
    print("Exit bound before clipping:", fee[-1])
    assert fee[-1] >= PRICE
    return [min(PRICE, min(fee[j:])) for j in range(bins + 1)]


def check(name, values, width):
    assert all(0 <= v < 2**width for v in values)
    packed = sum(v << (width * j) for j, v in enumerate(values))
    match = re.search(rf"def {name} : Nat :=\s*(0x[0-9a-fA-F]+)", TABLE.read_text(encoding="utf8"))
    assert match and int(match[1], 16) == packed, name
    print(name, len(values), "entries match")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check("increments", [u - x for x, u in enumerate(upper)], 5)
    check("rates", rates, 22)
    check("schedule", schedule(), 19)
    D = 5**5
    S = sum(4**i * 5**(5-i) for i in range(6))
    W = sum(4**digits(i) * 5**(20-digits(i)) for i in range(114))
    slack = PRICE * (994 * D**4 * S**3 - 1000 * D**7) - 1000 * 10004 * W * S**3
    assert slack > 0
    print("Scaled budget slack:", slack)
    for c in (2, 3):
        cap = (D * S**5 + 2 * D**6) * S**4
        left = 1000 * 10004 * 4**(4-c) * cap
        right = PRICE * 5**(4-c) * (994 * D**4 * S**6 - 1000 * D**10)
        assert left < right
        print("Window slack at coefficient", c, right-left)
