"""Recompute the eight strict comparisons for the third base-six window."""

from pathlib import Path
import re

from verify_six_cells import digits

FILE = (Path(__file__).resolve().parents[1] /
        "classification/lean/Classification/Six/Grid/Route.lean")


def weight(start, stop):
    return sum(4**digits(i) * 5**(25-digits(i)) for i in range(start, stop))


def verify(route):
    den = 5**5
    total = sum(4**j * 5**(5-j) for j in range(6))
    x = t = 0
    for y, u, z in route:
        assert x < y <= 6**5 and t <= z <= u < 6**5
        left = 10004 * 4 * (weight(t, z) * total**12 + den**17)
        right = 407 * 994 * 5 * total**9 * den**3 * weight(x, y)
        assert left < right
        if u > z:
            assert digits(y) + 1 <= digits(z)
            assert all(digits(y) + 2 <= digits(i) for i in range(z+1, u))
        print(f"({x},{t}) -> ({y},{u}) via {z}, ratio {right/left:.9f}")
        x, t = y, u
    assert x < 6**4 and 9*t > 2*6**5


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    source = FILE.read_text(encoding="utf8").split("def route : Rows :=")[1].split("]")[0]
    rows = [tuple(map(int, row)) for row in re.findall(r"\((\d+),(\d+),(\d+)\)", source)]
    assert len(rows) == 8
    verify(rows)
