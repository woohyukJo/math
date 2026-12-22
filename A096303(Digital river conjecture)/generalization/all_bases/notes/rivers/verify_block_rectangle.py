"""Finite integer examples for the two digit blocks in an affine rectangle.

A fixed positive Z includes all unchanged terms. The evaluated numbers are
Z+x_y+i*d_y and Z+x_y+i*d_y+b**W*(T+i*delta). This script assumes the
affine difference and does not simulate or assert an orbit identity.
"""

from collections import Counter
from random import Random


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def digit_sum(b, n):
    require(n >= 0, b, "negative input")
    total = 0
    while n:
        n, digit = divmod(n, b)
        total += digit
    return total


def length(b, n):
    result = 0
    while n:
        n //= b
        result += 1
    return result


def example(b, p, q, T, delta, cancel_one=False):
    require(b >= 2 and p >= 0 and q >= 0 and T >= 4)
    D = b - 1
    prefixes = b**p
    trials = 2 * prefixes + 1
    # The two small digit sums in the middle difference are at most
    # D*(length(b,T)+length(b,2)) in total. This spacing separates all
    # the differences, even though u is learned only after choosing y.
    stride = length(b, T) + length(b, 2) + 1
    h0 = length(b, T) + 3
    heights = [h0 + stride * j for j in range(trials)]
    L = heights[-1] + 2
    W = p + L + q
    B, block, i = b**L, b**W, b**(L + p)
    require(i == prefixes * B and i * b**q == block)

    # A fixed middle digit string puts selected y on both sides of
    # the wrap. The high part keeps the shifted integer nonnegative.
    middle = b**heights[trials // 2]
    high = b**(L + 2) + (abs(delta) + 7) * prefixes + 19
    if cancel_one:
        # Subtracting b**p in the high part gives D*(h0-1)-1 at
        # the first probe. For T=b this cancels the first middle change.
        require(T == b and delta == -1 and p >= 1)
        high = b**(p + h0 - 1)
    Z = (high * B + middle) * block + block // 2

    def lower(y):
        # Define the same lower-block family for every probe, evaluated
        # only at the requested y. No enumeration up to b**L is needed.
        rnd = Random(17 * y + 31 * b + q)
        a = rnd.randrange(prefixes)
        if cancel_one:
            a %= prefixes - 1
        return a, rnd.randrange(b**q), rnd.randrange(block)

    changes = set()
    probes = set()
    classes = {}
    pair = None
    errors, carries = Counter(), Counter()
    zeros = 0
    for h in heights:
        H = b**h
        require(T < H and h < L and H + T < B)
        # The unknown epsilon adds at most two, so target H-3 first.
        y = (H - 3 - Z // block) % B
        require(y not in probes)
        probes.add(y)
        a, tail, x = lower(y)
        d = a * b**(L + q) + y * b**q + tail
        require(0 <= y < B and 0 <= a < prefixes and 0 <= tail < b**q)
        require(0 <= x < block and 0 <= d < block)

        n = Z + x + i * d
        shifted = n + block * (T + i * delta)
        require(shifted == Z + (x + block * T) + i * (d + block * delta))
        require(shifted >= 0 and n % block == shifted % block)
        eps = (Z % block + x + i * tail) // block
        require(eps in (0, 1, 2))
        carry, m = divmod(middle + y + eps, B)
        require(carry in (0, 1) and m == n // block % B)
        u = H - m
        require(u == 3 - eps and 1 <= u <= 3 and m + T < B)
        require(shifted // block % B == m + T)
        errors[eps] += 1
        carries[carry] += 1

        upper = n // (B * block)
        new_upper = shifted // (B * block)
        require(upper == high + a + carry)
        require(new_upper == upper + prefixes * delta)
        mid_change = digit_sum(b, m + T) - digit_sum(b, m)
        formula = 1 - D * h + digit_sum(b, T - u) + digit_sum(b, u - 1)
        require(mid_change == formula and mid_change not in changes, b, h, u)
        changes.add(mid_change)
        high_change = digit_sum(b, new_upper) - digit_sum(b, upper)
        total = digit_sum(b, shifted) - digit_sum(b, n)
        require(total == mid_change + high_change, b, h)
        if h == h0 and cancel_one:
            require(total == 0, b, "first cancellation")
        zeros += total == 0

        key = (a, carry)
        if key in classes:
            old_h, old_mid, old_high, old_total = classes[key]
            require(old_high == high_change and old_mid != mid_change)
            require(old_total != total and (old_total != 0 or total != 0))
            if pair is None:
                pair = (key, old_h, h, old_total, total)
        else:
            classes[key] = (h, mid_change, high_change, total)

    require(len(changes) == trials and len(classes) < trials)
    require(pair is not None and zeros < trials)
    key, first, second, before, after = pair
    print(f"b={b:2} p={p} q={q} T={T:3} delta={delta:4} L={L:4} "
          f"probes={trials:3} zeros={zeros} class={key} "
          f"h=({first},{second}) total_changes=({before},{after})")
    return trials, errors, carries, zeros


if __name__ == "__main__":
    cases = [(2, 2, 3, 4, -9), (3, 2, 1, 13, 11), (4, 2, 2, 4, 0),
             (5, 1, 0, 19, -3), (6, 1, 2, 6, -1, True),
             (7, 1, 1, 7, 6), (8, 2, 3, 36, -51), (9, 1, 3, 119, 30),
             (10, 2, 2, 10, -1, True), (12, 1, 2, 139, -100),
             (15, 1, 3, 34, 821), (21, 0, 1, 83, -4)]
    total = zero = 0
    eps, carry = Counter(), Counter()
    for args in cases:
        count, errors, carries, zeros = example(*args)
        total += count
        zero += zeros
        eps.update(errors)
        carry.update(carries)
    require(set(eps) == {0, 1, 2} and set(carry) == {0, 1} and zero >= 2)
    print(f"Passed {len(cases)} affine rectangles and {total} probes, "
          f"including {zero} exact cancellations.")
    print("epsilon counts", dict(sorted(eps.items())), "carry counts", dict(sorted(carry.items())))
