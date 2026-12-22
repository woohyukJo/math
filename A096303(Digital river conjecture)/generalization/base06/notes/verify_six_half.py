"""Independent checks of the finite inputs in Six.Half."""

from verify_six_cells import digits as s


def scan(c, low, target, end):
    for i in range(12, end):
        # Enumerate every competing input below the target.
        valid = [x for x in range(low, target) if (x-i+c-1-2**i) % 5 == 0]
        if not valid:
            return i
        low = min(x+s(x) for x in valid) + c - s(i)
        assert low >= 0
    assert low >= target
    return end


def recovery():
    for m, cap in enumerate((10, 21, 63, 63, 63, 63), 2):
        v = cap
        for t in range(6):
            v = max(r+s(r) for r in range(v+1)) + t - (5*m+2)
            if v < 0:
                break
        assert v < 0
        print(f"m={m}, recovery by {t+1}")


def checkpoints():
    count = 0
    for c in (1, 2):
        for t in range(7):
            for x in range(t+1-c):
                if (x-t+c-1-2**t) % 5:
                    continue
                count += 1
                v, j = x, t
                while j+1 > v+c:
                    assert j < 12
                    v = v+s(v)+c-s(j) if v >= 0 else 20+v-s(-1-v)-s(j)
                    j += 1
    print(count, "lagging starts")
    assert count == 10


def levels():
    tests = [(0,3,3,36),(0,3,6,9),(0,3,6,39),(0,3,12,21),(0,3,12,51),
             (1,3,18,36),(1,3,18,72),(0,2,2,36),(0,2,6,40),(1,2,12,48),
             (0,2,18,57),(0,2,24,69)]
    for b, c, d, q in tests:
        assert s(d-1)+2 <= s(q)+c+5*b
        assert s(d-1)+1 <= s(q-1)+c
        assert 5*b+2+s(d) <= s(q-1)+c
        assert all(s(d-1-j)+s(j) == s(d-1) for j in range(d))
    print(len(tests), "level transitions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for row in [(3,0,324,129), (3,108,540,105), (2,144,432,94), (6,0,432,74)]:
        print(row, scan(*row))
    recovery()
    checkpoints()
    levels()
    x = 9
    for i in range(12):
        x += s(x)+3-s(i)
        assert x >= 0
    assert x == 71
