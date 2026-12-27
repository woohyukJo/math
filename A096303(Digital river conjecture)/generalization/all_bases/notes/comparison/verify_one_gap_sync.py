"""Integer identities used in OneGapSynchronization.md."""

from random import Random


def digit_sum(x, b):
    assert x >= 0
    total = 0
    while x:
        x, r = divmod(x, b)
        total += r
    return total


def signed(x, n, b):
    assert -b**n <= x < b**n
    return digit_sum(b**n + x, b) - 1


def check():
    rng = Random(19709)
    count = 0
    for b in (7, 11, 16, 31, 53, 73, 100, 101, 127, 163, 257):
        d = b - 1
        for k in (4, 5, 9):
            e = b**k
            q = e // b
            n = k + rng.randrange(1, 7)
            height = b**n
            for _ in range(150):
                c = rng.randrange(-(b // 5), b // 5 + 1)
                a = b + c
                j = rng.randrange(1, 5)
                i = rng.randrange(q)
                t = j * q + i
                x = rng.randrange(-e, 2 * e)
                y = (j - 1) * e + x
                assert -height <= y < height
                s_ = signed(y, n, b)
                sigma = signed(x, n if j == 1 else k, b) if x < 0 else digit_sum(x, b)
                assert s_ - digit_sum(t, b) + a == sigma - digit_sum(i, b) + a - 1
                assert (y - t + a - 1 - (x - i + a - 2)) % d == 0

                # The original displacement rule on the negative side.
                z = y - height
                assert signed(z, n + 1, b) + c + 2 == s_ + a
                assert (z + c + 1 - (y + a - 1)) % d == 0

                # Complement below the first release and the later targets.
                r = rng.randrange(e)
                cost = digit_sum(q - 1 - i, b)
                fall = -1 - r
                nxt = fall + signed(fall, n, b) + a - digit_sum(i, b)
                assert -1 - nxt == r + digit_sum(r, b) + 1 - a - d * (n - k + 1) - cost
                fall = e - 1 - r
                nxt = fall + digit_sum(fall, b) + a - 1 - digit_sum(i, b)
                assert e - 1 - nxt == r + digit_sum(r, b) - (a - 1) - d - cost

                # A single prescribed digit, then the two last-period digits.
                shift = rng.randrange(b)
                start = shift * q // b
                i = rng.randrange(start, q)
                assert digit_sum(i, b) == shift + digit_sum(i - start, b)
                prefix = d * q // b + (3 * b // 4) * q // (b * b)
                i = rng.randrange(prefix, q)
                assert digit_sum(i, b) == d + 3 * b // 4 + digit_sum(i - prefix, b)
                if b >= 101:
                    assert a - d - 3 * b // 4 <= -(d + 1) // 2 - 3
                count += 1
    print(f"{count} signed, complement and prefix samples passed")


if __name__ == "__main__":
    check()
