"""Recheck the base-seven route with direct integer sums."""

from fractions import Fraction
from pathlib import Path
import re

from verify_seven_cells import digits

FILE = (Path(__file__).resolve().parents[1] /
        "classification/lean/Classification/Seven/Grid/Route.lean")


def weight(start, stop):
    return sum(7**digits(i) * 8**(36-digits(i)) for i in range(start, stop))


def verify(route):
    den = 8**6
    total = sum(7**j * 8**(6-j) for j in range(7))
    x, t = 196, 0
    ratios = []
    for y, u, z in route:
        assert x < y < 7**6 and t <= z <= u < 7**6
        left = 10004 * (weight(t, z) * total**12 + den**18)
        right = 1215 * 994 * total**9 * den**3 * weight(x, y)
        assert left < right
        ratios.append(Fraction(right, left))
        if u > z:
            assert digits(y) + 2 <= digits(z)
            assert all(digits(y) + 3 <= digits(i) for i in range(z+1, u))
        x, t = y, u
    assert (x, t) == (16230, 33622)
    assert x < 7**5 and t > 2*7**5+7
    print("Checks:", len(route), "minimum ratio:", float(min(ratios)),
          "at step", 1+ratios.index(min(ratios)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    source = FILE.read_text(encoding="utf8").split("def route : Rows :=")[1].split("]")[0]
    rows = [tuple(map(int, row)) for row in re.findall(r"\((\d+),(\d+),(\d+)\)", source)]
    assert len(rows) == 66
    verify(rows)
