"""Independent integer checks for the phase-one base-six induction."""

from verify_six_cells import digits as s


def seed():
    start = [x for x in range(-647, 1890) if ((x - 1296 + 2) * pow(2, 1296, 5)) % 5 == 1]
    assert len(start) == 507
    values = set(start)
    for t in range(1296, 0, -1):
        if t > 214:
            assert len(values) > 1
        if t == 214:
            assert values == {1301}
        values = {(x+s(x) if x >= 0 else x+1294-s(-1-x))-s(t-1) for x in values}
    assert values == {1349}
    print("Seed:", len(start), "inputs, 1301 at 214, 1349 at zero")


def lag():
    envelope = []
    for x in range(9000):
        envelope.append(max(x+s(x), envelope[x-5] if x >= 5 else 0))
    for p in (1, 4):
        def update(bound, i):
            top = bound - (bound - i - p * pow(2, i, 5)) % 5
            assert 0 <= top < len(envelope)
            return max(3885, envelope[top]+1-s(i))

        v = 7275
        for i in range(6**5, 6**5+1296):
            v = update(v, i)
        assert v <= 7776+110
        w = 7776+276
        for i in range(6**6-150, 6**6):
            w = update(w, i)
        assert w <= 7275
        print("Lag phase", p, "opening bound", v, "closing bound", w)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    seed()
    lag()
