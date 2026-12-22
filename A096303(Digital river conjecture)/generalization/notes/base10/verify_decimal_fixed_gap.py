"""Direct residue maxima for the two fixed-gap checks in the decimal proof.

At each ceiling the linear term alone excludes a candidate more than 63
below the last representative. This implementation does not use the
monotonicity by thousand-blocks employed in the Lean proof.
"""


def s(x):
    return sum(map(int, str(x)))


def highest(bound, residue):
    z = bound - (bound - residue) % 9
    assert 0 <= z < 10**7
    return max(x + s(x) for x in range(z, max(-1, z-64), -9))


def delay():
    v = peak = 54
    for i in range(120, 10000):
        v = highest(max(54, v), i + 3*(-1)**i) + 1 - s(i)
        peak = max(peak, v)
    assert (peak, v) == (1122, 22)
    print("delay: peak and terminal", peak, v)


def repair():
    v = 1_001_330
    for u in reversed(range(1000)):
        v = max(40_000, highest(v, -u - 3*(-1)**u) + s(u) - 62)
    assert v == 992_911 and v + 6500 <= 10**6
    print("repair: terminal and gap", v, 10**6 - v)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    delay()
    repair()
