"""Independent integer checks for the decimal restart and fast ascent."""
from itertools import count


def digits(x):
    return sum(map(int, str(x)))


def floor_image(x, stride=1):
    # Any y > x + s(x) already exceeds the candidate at x.
    return min(y + digits(y) for y in range(x, x + digits(x) + 1, stride))


def restart(start, phase):
    lower = 0
    for i in range(start, 340):
        if lower >= 100 * ((i + 99) // 100):
            return i
        # phase = i - 2 - height (mod 9)
        first = next(y for y in count(lower) if (i - 2 - y) % 9 == phase)
        lower = floor_image(first, 9) + 3 - digits(i)
        assert lower >= 0
        phase = 2 * phase % 9
    raise AssertionError((start, phase))


def catch(start):
    lower = 0
    for i in range(start, 133):
        if lower >= 10 * i:
            return i
        lower = floor_image(lower) + 10 - digits(i)
        assert lower >= 0
    raise AssertionError(start)


def backward():
    bound = 58
    for j in reversed(range(1000)):
        peak = max(y + digits(y) for y in range(bound + 1))
        bound = max(0, max(27 - 2, peak) - 2 - digits(j))
        assert bound <= 58
    return bound


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for start in (100, 101):
        times = [restart(start, q) for q in (1, 2, 4, 5, 7, 8)]
        print("restart", start, times)
    times = [catch(i) for i in range(12)]
    assert max(times[:5]) <= 42
    print("catch", times)
    print("reverse terminal", backward())
