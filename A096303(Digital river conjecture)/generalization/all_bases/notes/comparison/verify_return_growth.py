"""Integer period bounds for the inverse-time coordinate in ReturnGrowth."""
from functools import cache


def first_periods(top, k, s):
    """A drop of 1/k, price s/b and b < top."""
    assert k >= 1 and 0 < s < top
    lhs, rhs, n = s, s+top, 1
    while lhs < rhs:
        lhs *= k+1
        rhs *= k
        n += 1
    assert (k+1)**(n-1)*s >= (top+s)*k**(n-1)
    return n


@cache
def levels(e, k=1, depth=3):
    """Radii in units of 1/b, simultaneously on 2^e <= b < 2^(e+1)."""
    assert e >= 10 and k >= 1 and depth >= 1
    base, top = 1 << e, 2 << e
    grid = [1 << j for j in range(e+1)]
    tables = [tuple((s, first_periods(top, k, s)) for s in grid)]
    for _ in range(1, depth):
        table = []
        for s in grid:
            m = n = 0
            while m < top:
                gain = max(min(base-1, s+m-u-1)//count
                           for u, count in tables[-1])
                if gain < 1:
                    break
                m += gain
                n += 1
            if m >= top:
                table.append((s, n))
        assert table
        tables.append(tuple(table))
    return tuple(tables)


def bound(table, hits=1):
    """Return an integer reduction, a witnessing radius and elapsed periods."""
    assert hits >= 1
    return min((s+hits*n+4, s, hits*n) for s, n in table)


def launch(e, k):
    """Two additional levels above a velocity with drop 1/k."""
    first, second = levels(e, k, 2)
    data = (bound(first), bound(second), bound(second, 2))
    assert max(n for _, _, n in data)*10 < 1 << e
    return tuple(r for r, _, _ in data)


def direct(e):
    """Three additional levels above a field with unit drop."""
    data = tuple(map(bound, levels(e)))
    assert all(n*100 < 1 << e for _, _, n in data)
    return tuple(r for r, _, _ in data)


def check():
    for e in range(18, 27):
        d, a, b = direct(e), launch(e, 3), launch(e, 4)
        print(e, "direct", d, "drop 1/3", a, "drop 1/4", b)
        assert all(0 < r < t < u < (1 << e)//100
                   for r, t, u in (d, a, b))
        assert all(launch(e, k)[2] < (1 << e)//10 for k in range(3, 9))
    assert direct(21) == (29, 235, 1357)
    assert launch(21, 4)[2] == 980


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
