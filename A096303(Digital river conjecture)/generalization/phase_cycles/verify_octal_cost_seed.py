"""Regenerate the two integer witnesses and compare to the checked Lean data.
Run with --print to display their hexadecimal encodings. No files are changed.
"""
from fractions import Fraction
from pathlib import Path
import re
import sys

T = 10_000
r = Fraction(22, 25)
L = sum(r**i for i in range(8))
path = Path(__file__).resolve().parents[1] / "classification/lean/Classification/OctalCostData.lean"


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def digits(x):
    return sum(int(c) for c in oct(x)[2:])


def witness(a):
    phases = {1, 2, 4} if a == 1 else {3, 5, 6}
    # Use every smaller position, including jumps longer than 63.
    jump = [min(j for j in range(t, t+4) if (j-1) % 7 in phases)
            for t in range(512)]
    costs = {j: int(T*r**j) for j in range(-515, 22)}
    values = [0]
    for y in range(1, 512):
        values.append(min(values[x]+costs[digits(x)-jump[y-x]] for x in range(y)))
    require(values == sorted(values) and values[-1] < 2**19, "field bounds")
    word = sum(v << (19*i) for i, v in enumerate(values))
    return word, values


def check(a, packed):
    word, values = witness(a)
    require(word == packed, ("packed witness", a))
    if "--print" in sys.argv:
        print(hex(word))
    corrections = [37000 if a == 1 else 35600, 45000, 54000, 63000, 70000]
    target = 11387 if a == 1 else 12940
    mass = values[-1]
    for k, correction in enumerate(corrections, 3):
        # Check the carry allowance directly on all 512 seed values.
        for t, value in enumerate(values):
            if value > correction:
                reserve = T*r**(7*k-2)*(r**(-t)-r**(-2))
                require(value-correction <= reserve, ("reserve", a, k, t))
        mass = L*mass-(L-1)*correction
    require(mass >= target*L**7+T*(16*8+135), ("mass", a))
    ceiling = T*(1+r/L**4+2*r**a/L**6)
    require(target*r**a > ceiling, ("clock", a))
    print(f"a={a} seed={values[-1]} lower={float(target*r**a):.6f} "
          f"upper={float(ceiling):.6f}")


if __name__ == "__main__":
    words = re.findall(r"0x[0-9a-f]+", path.read_text(encoding="utf-8"))
    require(len(words) == 2, "expected two packed tables")
    for a, word in enumerate(words, 1):
        check(a, int(word, 16))
