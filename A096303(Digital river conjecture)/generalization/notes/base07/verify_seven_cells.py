"""Reconstruct Seven.Cell.Data from scratch. Lean checks the inequalities independently."""

from pathlib import Path
import re

SIZE, WIDTH, PRICE = 2401, 18, 1215000
TABLE = (Path(__file__).resolve().parents[2] /
         "classification/lean/Classification/Seven/Cell/Data.lean")


def digits(x):
    total = 0
    while x:
        x, d = divmod(x, 7)
        total += d
    return total


# At the next clock only the residue modulo six needs to be retained.
upper = [max(t + digits(t) for t in range(x, -1, -6)) for x in range(SIZE)]
rates = [5000 * 7**50 * 8**k // (8**50 * 7**k) for k in range(104)]


def schedule():
    bins = (SIZE + WIDTH - 1) // WIDTH
    fee = [10**10] * (bins + 1)
    fee[0] = 0

    def send(x, length, b, cost):
        for n in reversed(range(length)):
            k = b + digits(n)
            x = upper[x] + k - 47
            if x < 0:
                return
            if x >= SIZE:
                fee[-1] = min(fee[-1], cost + rates[k])
                return
            cost += 2 * rates[k]
        fee[x // WIDTH] = min(fee[x // WIDTH], cost)

    # A partial block starts after the step that entered the cell.
    for n in range(49):
        for b in range(92):
            k = b + digits(n)
            if k < 92:
                for q in (2, 4):
                    x = k + 1
                    residue = (49 - n - b - q) % 6
                    send(max(0, x - (x - residue) % 6), n, b, rates[k])

    # Monotonicity allows suffix minima. Only higher bins need relaxation.
    for j in range(bins):
        cost = min(fee[j:-1])
        top = min(SIZE-1, (j + 1)*WIDTH - 1)
        for b in range(92):
            for q in (2, 4):
                send(top - (top + b + q) % 6, 49, b, cost)
    print("Exit bound before clipping:", fee[-1])
    assert min(fee[-2:]) >= PRICE
    return [min(PRICE, min(fee[j:])) for j in range(bins)]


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
    check("rates", rates, 23)
    check("schedule", schedule(), 21)
    D = 8**6
    S = sum(7**i * 8**(6-i) for i in range(7))
    W = sum(7**digits(i) * 8**(24-digits(i)) for i in range(350))
    slack = PRICE * 64 * (994*D**4*S**3 - 1000*D**7) - 1000*10004*49*W*S**3
    assert slack > 0
    print("Scaled budget slack:", slack)
