"""Finite ordered test and small integer checks for OneGapTest.md.

No default test attempts the asymptotic meshes in the theorem.
"""

from random import Random


def digit_sum(x, b):
    assert x >= 0
    total = 0
    while x:
        x, r = divmod(x, b)
        total += r
    return total


def signed(x, b, k):
    return digit_sum(x, b) if x >= 0 else (b - 1) * k - 1 - digit_sum(-1 - x, b)


def first(b, a, p, t, floor):
    return -floor + (pow(2, t, b - 1) * p + t - a + 1 + floor) % (b - 1)


def next_minimum(b, k, a, i, value, size):
    order = (b - 1) * k
    return a - digit_sum(i, b) + min(
        z + signed(z, b, k)
        for z in range(value, min(size, value + order + 2), b - 1)
    )


def ordered_test(b, k, a, p, t, floor, allowance):
    """Return the first stop type, its clock and its minimal height."""
    size = b**k
    assert 0 <= t <= size and 0 <= floor <= size
    value = first(b, a, p, t, floor)
    for i in range(t, size + 1):
        if value < -size:
            return "underflow", i, value
        if value >= size:
            return "hit", i, value
        if i == size:
            good = size - 1 - value <= allowance
            return ("near" if good else "miss"), i, value
        value = next_minimum(b, k, a, i, value, size)
    raise AssertionError("unreachable")


def explicit_test(b, k, a, p, t, floor, allowance):
    d = b - 1
    size = b**k
    reachable = {
        z for z in range(-floor, size)
        if (z - t + a - 1 - pow(2, t, d) * p) % d == 0
    }
    for i in range(t, size):
        outputs = {z + digit_sum(size + z, b) - 1 + a - digit_sum(i, b)
                   for z in reachable}
        value = min(outputs)
        if value < -size:
            return "underflow", i + 1, value
        if value >= size:
            return "hit", i + 1, value
        reachable = {v for start in outputs for v in range(start, size, d)}
        assert reachable == set(range(value, size, d))
    value = min(reachable)
    return ("near" if size - 1 - value <= allowance else "miss"), size, value


def check():
    rng = Random(20697)
    samples = 0
    for b in range(3, 8):
        for k in (1, 2):
            size = b**k
            for _ in range(75):
                args = (b, k, rng.randrange(-b, b + 1), rng.randrange(b - 1),
                        rng.randrange(size), rng.randrange(size + 1), rng.randrange(size))
                assert ordered_test(*args) == explicit_test(*args)
                samples += 1
    print(f"{samples} ordered tests agree with the explicit reachable sets")

    samples = 0
    for b in (13, 16, 31, 53, 97, 127, 256, 301):
        d = b - 1
        for _ in range(100):
            a = rng.randrange(-(b // 5), b // 5 + 1)
            p = rng.randrange(d)
            j = rng.randrange(15, 42)
            t = rng.randrange(3)
            k = b**j
            order = d * k
            minimum = first(b, a, p, t, 2 * order)
            delta = minimum + 2 * order
            assert digit_sum(-1 - minimum, b) == digit_sum(2*d - 1, b) + d*j - delta
            for i in (t, t + 1):
                minimum += signed(minimum, b, k) + a - digit_sum(i, b)
                assert minimum < 0
            small = minimum % d
            bound = small + signed(small, b, k) + a - digit_sum(t + 2, b)
            assert bound <= 3*b
            n = rng.randrange(k, k * b**5)
            z = first(b, a, p, t, 2*d*n)
            for i in (t, t + 1):
                z += signed(z, b, n) + a - digit_sum(i, b)
                assert z >= -2*d*n
            if z < minimum:
                assert z + signed(z, b, n) + a - digit_sum(t+2, b) >= 3*b
            samples += 1
    print(f"{samples} power-order and three-clock samples passed")

    samples = 0
    for b in (17, 22, 49, 73, 100, 101, 127, 255, 370):
        d = b - 1
        for _ in range(100):
            w = b**rng.randrange(2, 20)
            h = rng.randrange(w, b*w)
            if 2*h <= 3*w:
                pivot = w + ((b + 1) // 2) * (w // b)
            elif 2*h <= (b+2)*w:
                pivot = ((h + w - 1) // w) * w
            else:
                pivot = b*w
            assert b*h <= b*pivot <= (2*b-2)*h
            assert 2*digit_sum(pivot, b) <= b+4

            h0 = rng.randrange(20, 50)
            gap = rng.randrange(1, b)
            extra = 2 + 3*max(0, gap - 2)
            r = h0 + extra
            n = 6*r + rng.randrange(1, b**rng.randrange(0, 100)+1)
            power = b**h0
            while power < 2*d*n:
                power *= b
            deadline = b**(r-1)
            allocation = d*n*deadline // 8
            assert power * b**extra <= allocation
            assert 2*r + 1 + n.bit_length() < n // 2
            samples += 1
    print(f"{samples} reverse-pivot and delayed-order samples passed")


if __name__ == "__main__":
    check()
