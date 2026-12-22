"""Independently recover the exact phase-one costs of Six.One.Data."""

from pathlib import Path
import re

from verify_six_cells import SIZE, digits, rates

TARGET = 405300
TABLE = (Path(__file__).resolve().parents[2] /
         "classification/lean/Classification/Six/One/Data.lean")


def costs():
    price = [10**10] * (SIZE + 1)
    price[4] = 0

    def follow(x, u, c, cost):
        # Use forward clock digits and the signed, unbiased coefficient.
        for t in range(u, 36):
            k = c - digits(t)
            x += digits(x) + k
            if x < 0:
                return
            if x >= SIZE:
                price[-1] = min(price[-1], cost + rates[45+k])
                return
            cost += 2 * rates[45+k]
        price[x] = min(price[x], cost)

    for u in range(36):
        for v in range(-40, 24):
            c = v + digits(u)
            for x in range(41 + v):
                if (x - u + c - 2) % 5 == pow(2, u+1, 5):
                    follow(x, u+1, c, rates[45+v])

    for x in range(SIZE):
        start = min(price[x:-1])
        for c in range(-35, 34):
            if (x + c - 1) % 5 == 1:
                follow(x, 0, c, start)
    assert price[-1] >= TARGET
    print("Exit bound before clipping:", price[-1])
    return [min(TARGET, min(price[x:-1])) for x in range(SIZE)]


def check(name, values, width):
    match = re.search(rf"def {name} : Nat :=\s*(0x[0-9a-fA-F]+)", TABLE.read_text(encoding="utf8"))
    packed = int(match[1], 16)
    for value in values:
        packed, field = divmod(packed, 2**width)
        assert field == value
    assert packed == 0
    print(name, len(values), "entries match")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check("digits", [digits(x) for x in range(SIZE)], 5)
    check("schedule", costs(), 19)
    D = 5**5
    S = sum(4**j * 5**(5-j) for j in range(6))
    left = 1000 * 10004 * 4 * (D*S**5 + D**6) * S**4
    right = TARGET * 5 * (994*D**4*S**6 - 1000*D**10)
    assert left < right
    print("Scaled window slack:", right - left)
