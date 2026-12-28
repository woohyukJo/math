"""Check the inputs of the inverse certificate and both deficit conventions."""
from collections import Counter
from pathlib import Path
from random import Random
import re

from verify_binary_returns import interval_length, possible
from verify_early_release import digits
from verify_zero_lead_rows import cycles, orbit_count


def remaining():
    rows = []
    counts = Counter()
    for b in range(128, 4096):
        D = b-1
        n = interval_length(b)
        for c in cycles(b):
            counts["cycles"] += 1
            if not possible(b, c, n):
                continue
            y = min(c)
            G = orbit_count(b, len(c))
            one = sum(2*x < D for x in c) == 1
            signed = (y <= 2 and D % y == 0 and
                      D//y == 2**(len(c)//2)+1 and len(c) % 2 == 0)
            if one:
                assert D % (2**len(c)-1) == 0
                assert G <= n and (G+1)*len(c)-1 <= b//2-2
                counts["one zero"] += 1
            elif signed and G <= n:
                assert 2*len(c) <= b//2-2
                counts["signed powers"] += 1
            else:
                assert G == len(c) > n
                assert b <= 546 and (not signed or (b, y) == (258, 1))
                counts["inverse test"] += 1
                rows.append((b, y, len(c), n))
    table = Path(__file__).with_suffix(".c").read_text(encoding="utf-8-sig")
    supplied = re.findall(r"^\s*\{(\d+), (\d+), (\d+), (\d+)\},?$",
                          table, flags=re.MULTILINE)
    assert sorted(rows) == sorted(tuple(map(int, row)) for row in supplied)
    assert len(rows) == 42 and counts["cycles"] == 57180
    print(dict(counts))
    return rows


def chart(b, y, period, rng):
    D = b-1
    s = lambda x: digits(b, x)
    T = b**6
    a = rng.randint(6, D//2+3)
    t = rng.randrange(1, 40*b+1)
    phase = y*pow(2, rng.randrange(period), D) % D
    r = (a-1+t-phase) % D
    v = r + D*rng.randint(1, 100*b)
    x = b*T-1-v
    clock = T-1-t
    assert (x-clock+a-1) % D == phase
    w = x+s(x)+a-s(clock)
    deficit = b*T-1-w
    assert (w-clock-1+a-1) % D == 2*phase % D
    assert v+s(v) == deficit+D+a+s(t)
    Y = deficit+D+a+s(t)
    assert (Y-2*r) % D == 0
    via_digit = {Y-k for k in range(r, 4*D+1, D)
                 if k <= Y and s(Y-k) == k}
    expected = {z for z in range(max(0, Y-4*D), Y+1)
                if z % D == r and z+s(z) == Y}
    assert v in expected == via_digit

    # The count formula on the last b ordinary inputs.
    t = rng.randrange(1, b//2-1)
    v = (a-1+t-phase) % D + D*rng.randint(0, b-2)
    x = b*T-1-v
    clock = T-1-t
    m, rem = divmod(x-b*clock-b+a-phase, D)
    assert not rem and T-b <= x//b < T
    q = (b+phase-a-m)//b
    m1 = m+(2*phase)//D-q
    w = x+s(x)+a-s(clock)
    assert w == b*(clock+1)+b-a+(2*phase % D)+D*m1
    z = a+m1
    if 1 <= z <= D-1:
        if 2*phase < D:
            assert z != phase and a+m == z+int(z < phase)
        else:
            assert z != phase+1 and a+m == z-int(z > phase+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rng = Random(561)
    for b, y, period, n in remaining():
        assert 40*b < b*b
        assert (b-1)+b//2+3+40*b*(3*(b-1)+b//2+3) < 150*b*b < b**4
        assert 150*b*b < 2**31
        for _ in range(120):
            chart(b, y, period, rng)
    print("The 42 C rows and 5040 paired backward/forward charts agree.")
