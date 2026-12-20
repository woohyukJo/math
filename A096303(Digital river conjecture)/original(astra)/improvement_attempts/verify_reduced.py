"""Finite inputs of the revised A096303 argument. Python >= 3.10. No files or packages."""
from collections import Counter

if not __debug__:
    raise SystemExit("Run without -O")

s = int.bit_count
counts = Counter()


def F(x):
    assert x >= 0
    return x + s(x)


def G(x):
    # Earlier inputs u < x - bits(x) cannot beat F(x).
    return max(F(u) for u in range(max(0, x - x.bit_length()), x + 1))


def word(label, update, n, start, prefix):
    x = peak = start
    for j in reversed(range(1 << n)):
        x = update(x, s(j) + prefix)
        peak = max(x, peak)
    counts[label] += 1 << n
    return x, peak


def reverse():
    for h, n, b, bound in [(65, 7, 84, 289), (289, 8, 557, 1096)]:
        def step(x, cost):
            return max(h, 1 + G(x) - cost)

        assert word("reverse", step, n, b, 1) == (b, b)
        assert word("reverse", step, n, b, 0) == (bound, bound)
        print("reverse", h, n, b, bound)


def carry():
    # First k is 9. Each row gives the last k, log length, invariant and peak.
    rows = [
        (9, 0, 5, 6), (10, 0, 6, 7), (12, 0, 8, 9), (16, 0, 12, 13),
        (22, 0, 18, 19), (29, 2, 25, 30), (42, 2, 38, 43),
        (55, 3, 51, 61), (87, 3, 83, 93), (150, 2, 146, 152),
        (271, 3, 267, 276),
    ]
    lo = 9
    for hi, n, b, peak in rows:
        def step(x, cost):
            return max(0, max(hi - 3, G(x) - 1) - cost)

        end, m = word("carry", step, n, b, 1)
        _, last = word("carry", step, n, b, 0)
        assert end <= b and max(m, last) == peak
        assert peak + 1 + 2 * (peak + 1).bit_length() + 4 <= 2 * lo
        print("carry", lo, hi, n, b, peak)
        lo = hi + 1
    assert lo == 272

    def shifted(z, cost):
        return max(149, G(z)) - cost

    assert word("carry", shifted, 6, 157, 1) == (157, 157)
    assert word("carry", shifted, 6, 157, 0) == (256, 256)


def forward():
    for h, n, peak in [(16, 7, 36), (32, 9, 68)]:
        x = m = h
        for i in range(1 << n):
            x = max(h, G(x) - s(i))
            m = max(x, m)
            counts["forward"] += 1
        assert (x, m) == (h, peak)
        print("forward", h, n, m)


def cap():
    z = 127
    for j in range(128, 512):
        z = min(j, max(16, 1 + G(z)) - s(j))
        counts["cap"] += 1
    assert z == 255
    for d, start, end in [(9, 255, 513), (10, 548, 769)]:
        z = start
        for t in range(128):
            assert z < 1 << d
            z = max(15, G(z)) - s(t)
            counts["cap"] += 1
        assert z == end
        print("cap", d, z)


def inverse():
    targets = {60}
    for t in reversed(range(56, 64)):
        before = set()
        for y in targets:
            f = y + s(t) - 1
            for x in range(max(0, f - 7), min(f, 127) + 1):
                if F(x) == f:
                    before.add(x)
                counts["inverse"] += 1
        assert before <= set(range(60, 70))
        print("inverse", t, sorted(before))
        targets = before
    assert not targets


def early():
    x = 289
    for n, upper in enumerate([228, 168, 108, 49, -12]):
        x = G(x) - 65 + s(n)
        assert x == upper
        counts["entry"] += 1
    states = set()
    exits = set()
    for i in range(1, 39):
        if i <= 5:
            states.update(range(i))
        counts["early"] += len(states)
        states = {F(v) + 1 - s(i) for v in states}
        exits.update((i + 1, v) for v in states if v < 0 or v >= i + 1)
        states = {v for v in states if 0 <= v < i + 1}
    assert not states
    assert exits == {(4, -1), (5, 5), (6, -1), (10, -1), (15, -2), (39, -2)}
    for t, v in exits:
        if v < 0:
            assert 64 - s(t) - F(-1 - v) >= t + 1 + 16
    print("early", sorted(exits))


def base():
    states = set(range(-32, 85))
    for t in range(256, 79, -1):
        counts["base"] += len(states)
        states = {y + (s(y) if y >= 0 else 64 - s(-1 - y)) - s(t - 1)
                  for y in states}
    assert states == {62}
    print("base", 64, 79, states)


if __name__ == "__main__":
    for check in (reverse, carry, forward, cap, inverse, early, base):
        check()
    print(dict(counts), "total", sum(counts.values()))
