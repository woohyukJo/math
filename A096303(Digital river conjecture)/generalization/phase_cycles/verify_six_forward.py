"""Independent residue-max checks for Six.weak and Six.lagShort.

The direct calculation stores exact prefix maxima separately in each
residue class. The kernel proof uses only the last five representatives.
"""


def digits(x):
    total = 0
    while x:
        x, r = divmod(x, 6)
        total += r
    return total


def maxima():
    best = [None] * 5
    result = []
    for x in range(1296):
        best[x % 5] = max(best[x % 5] or 0, x + digits(x))
        result.append(best.copy())
    return result


def compare(table, a, c, floor, p):
    v = peak = floor
    for t in range(1296):
        cap = max(floor, v)
        if (a, c) == (1, 1):
            cap = min(cap, t-1)
        r = (t+1-c+pow(2, t, 5)*p) % 5
        best = table[cap][r] if cap >= 0 else None
        v = 0 if best is None else max(0, best+c-digits(t))
        peak = max(peak, v)
    assert peak <= 272 and v+4 <= floor
    return peak, v


def placement(m, e):
    # Direct checks on modest test exponents. The Lean construction
    # proves all the required identities at unbounded exponents.
    p = 6**m
    h = m+1
    d = p-5*m-4
    assert d > e
    n = (6**(d-e)-1)//5
    v = 6*(n*6**(p-1)-1)+3
    drift = 6**h-5*h-2
    assert digits(n)+e == d
    assert digits(6*v-2)+e == drift+3
    assert digits(6*v-1)+e == drift+4
    assert all(digits(6*v+i)+e == drift+digits(i) for i in range(18))
    assert 6*v+18 == n*6**(p+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    table = maxima()
    for a, c, floor in ((1, 0, 110), (2, 1, 60), (1, 1, 110)):
        print("mode", a, c, [compare(table, a, c, floor, p) for p in (a, 5-a)])
    for m in (2, 3, 4):
        for e in (0, 1, 7):
            placement(m, e)
    print("nine sample placements checked")
