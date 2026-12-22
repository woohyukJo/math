"""Top-down first exits of x -> x + s_b(x) + d at a radix power."""


def exit_vector(b: int, d: int, k: int) -> list[int | None]:
    """Return first-exit offsets indexed by 0 <= x < d + (b-1)*k.

    A start already at or above b**k has offset x - b**k. For d=0
    the fixed point x=0 has no exit and its entry is None, if present.
    The memo is shared only among the starts of this call.
    """
    if not all(isinstance(t, int) for t in (b, d, k)):
        raise TypeError("b, d and k must be integers")
    if b < 2 or d < 0 or k < 0:
        raise ValueError("expected b >= 2, d >= 0 and k >= 0")

    powers = [1]
    for _ in range(k):
        powers.append(powers[-1] * b)
    memo = {}

    def first_exit(x):
        if x >= powers[k]:
            return x - powers[k]
        if x == d == 0:
            return None

        # Evaluate the recursive subproblems on an explicit call stack
        # so the number of digits is independent of Python's recursion limit.
        key = (d, k, x)
        stack = []
        while True:
            offset = memo.get(key)
            if offset is None:
                drift, level, start = key
                if level <= 1:
                    # Before this exit the digit sum is the input itself.
                    z = start
                    while z < powers[level]:
                        z = 2 * z + drift
                    offset = z - powers[level]
                    memo[key] = offset
                else:
                    # Within child t the high digit contributes t to the drift.
                    t, r = divmod(start, powers[level - 1])
                    stack.append((key, t))
                    key = (drift + t, level - 1, r)
                    continue

            while stack:
                parent, t = stack.pop()
                drift, level, _ = parent
                width = powers[level - 1]
                # The current position is (t+1)*width + offset. Consume
                # every skipped child without taking any extra orbit step.
                skipped, r = divmod(offset, width)
                t += 1 + skipped
                if t < b:
                    stack.append((parent, t))
                    key = (drift + t, level - 1, r)
                    break
                offset = (t - b) * width + r
                memo[parent] = offset
            else:
                return offset

    try:
        return [first_exit(x) for x in range(d + (b - 1) * k)]
    finally:
        memo.clear()
