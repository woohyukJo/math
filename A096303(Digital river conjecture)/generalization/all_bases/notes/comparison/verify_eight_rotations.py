"""Integer enclosures for the descent estimate in EightRotations."""
from bisect import bisect_left

S = 2**112


def scale_grid():
    # Sixteen equal subintervals of [2**(-k-1), 2**(-k)].
    return [0] + [j*(S >> (k+5)) for k in range(64, -1, -1)
                  for j in range(17 if k < 64 else 16, 33)]


def minorant(grid, numer, denom):
    # On grid cell i, 1/(1+M) >= numer[i]/denom[i].
    # evaluate() must retain the old slopes while the next table is filled.
    numer, denom = tuple(numer), tuple(denom)
    prefix = [0]
    for i in range(1, len(grid)):
        prefix.append(prefix[-1]+(grid[i]-grid[i-1])*numer[i]//denom[i])

    def evaluate(x):
        assert 0 <= x <= S
        if not x:
            return 0
        i = bisect_left(grid, x)
        return prefix[i-1]+(x-grid[i-1])*numer[i]//denom[i]

    return evaluate


def check_isolation():
    grid = [0, S//2, S]
    numer, denom = [1, 2, 3], [1, 5, 4]
    low = minorant(grid, numer, denom)
    point = 3*S//4
    expected = (S//2)*2//5+(S//4)*3//4
    assert low(point) == expected
    numer[2], denom[2] = 1, 2
    assert low(point) == expected


def certify(w=(13*S+71)//72):
    grid = scale_grid()
    assert grid[0] == 0 and grid[-1] == S
    assert all(a < b for a, b in zip(grid, grid[1:]))
    assert 0 < w <= (13*S+71)//72
    # On [0,1] the generic majorant for M_j(r) is 7/6+r.
    numer = [6*S for x in grid]
    denom = [13*S+6*x for x in grid]
    result = [w]
    for order in range(1, 9):
        lower = minorant(grid, numer, denom)
        new_w = min((w+1)//2, w-lower(w))
        if order < 8:
            z = S
            n = 0
            for i in range(len(grid)-1, 0, -1):
                while 6*z > 6*w+19*grid[i] and n < 100000:
                    z = lower(z)
                    n += 1
                numer[i], denom[i] = 6*S, 13*S+6*grid[i]
                if n and n*denom[i] > (n+1)*numer[i]:
                    numer[i], denom[i] = n, n+1
        result.append(new_w)
        w = new_w
    assert result[7] <= S >> 26
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_isolation()
    result = certify()
    print("width exponents", [(S//w).bit_length()-1 for w in result])
    print("eighth width at scale 2**112", result[7])
