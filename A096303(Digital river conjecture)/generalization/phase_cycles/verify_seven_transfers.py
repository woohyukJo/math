"""Independent arithmetic checks for the base-seven transfers."""

from verify_seven_cells import digits as s


def fast(c, i, p, target, deadline):
    # Full enumeration on each finite lower interval, up to the target.
    x = 0
    while x < target and i < deadline:
        first = x + (i-c+1+p*(-1)**i-x) % 6
        x = min((z+s(z)+c-s(i) for z in range(first, target, 6)), default=target)
        assert x >= 0
        i += 1
    assert x >= target
    return i


def test_speed():
    for c, t in ((4,51), (7,49), (8,49)):
        hits = [fast(c, i, p, 343, t) for i in range(3) for p in (2,4)]
        print("coefficient", c, "local deadline", max(hits))
    for c in (7,8):
        assert max(fast(c, i, p, 686, 98) for i in range(11) for p in (2,4)) <= 93
    assert max(fast(3, i, p, 2401, 473) for i in range(3) for p in (2,4)) <= 473
    for v, bound in ((19,7), (37,10), (67,12), (121,13), (205,15), (373,18), (709,19)):
        assert all(x+s(x) <= v+7 and s(x) <= bound for x in range(v+1))


def test_lag():
    for p in (2,4):
        limit = 120
        for i in range(2401):
            maximum = min(i-1, max(120, limit))
            eligible = range((i+p*(-1)**i) % 6, maximum+1, 6)
            limit = max((x+s(x)+1-s(i) for x in eligible), default=0)
            assert limit <= 401
        assert limit <= 120
    latest = 0
    for i in range(11):
        for x in range(i):
            if (x-i) % 6 not in (2,4):
                continue
            j, z = i, x
            while 0 <= z < j:
                z += s(z)+1-s(j)
                j += 1
                assert j <= 23
            if z < 0:
                assert z >= -5
                z += 54 - s(-1-z) - s(j)
                j += 1
                assert j <= z
            latest = max(latest, j)
    print("lag recovery by", latest)


def terminal(exponent):
    height = 7**exponent - 300*exponent
    def large_sum(x):
        value = 0
        base = 7**32
        while x:
            x, r = divmod(x, base)
            value += s(r)
        return value
    def offset(t, w):
        y = 6*height-2-w-s(w)-s(t)
        for j in range(t-1, 0, -1):
            y += large_sum(y)-1-s(j-1)
        return y
    left, right = offset(228,4), offset(186,8)
    drift = left - right - large_sum(right)
    assert 150*exponent <= drift <= 400*exponent
    assert drift % 6 == 1 and left % 6 == 1 and right % 6 == 3
    print("terminal offsets above 6h", left-6*height, right-6*height, "post drift", drift)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    test_speed()
    test_lag()
    terminal(10000)
