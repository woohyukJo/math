"""Finite checks for return windows, using no external packages.

A color is the first actual orbit value at or above n=b**h. Different
colors certify separation only up to this crossing. They make no claim
about subsequent meetings. Both endpoints of a window are included.
"""

from bisect import bisect_left
from itertools import accumulate


def require(test, *context):
    if not test:
        raise AssertionError(context)


def cycle(r, m):
    phases = [r]
    while 2 * phases[-1] % m != r:
        phases.append(2 * phases[-1] % m)
    return phases


def exits(b, h, e):
    """Evaluate the first-exit recurrence in descending order of x."""
    n = b**h
    digits = [0] * n
    for x in range(1, n):
        digits[x] = digits[x // b] + x % b
    step = [x + digits[x] + e for x in range(n)]
    color = [None] * n
    for x in reversed(range(1 if e == 0 else 0, n)):
        y = step[x]
        color[x] = y if y >= n else color[y]
    return step, color


def representatives(b, e, m, phases, color):
    """Choose one small start per exit, then iterate it independently."""
    n = len(color)
    starts = {}
    for x in range(1 if e == 0 else 0, min(120, n // 100 + 1)):
        if (x + e) % m in phases:
            starts.setdefault(color[x], x)
    require(len(starts) >= 2, b, e, "need multiple exits")
    visits = {r: [] for r in phases}
    for terminal, x in starts.items():
        points = {r: [] for r in phases}
        while x < n:
            require(color[x] == terminal, b, e, x, terminal)
            r = (x + e) % m
            points[r].append(x)
            z, digits = x, 0
            while z:
                z, digit = divmod(z, b)
                digits += digit
            x += digits + e
            require((x + e) % m == 2 * r % m, b, e, x, r)
        require(x == terminal, b, e, "wrong first exit")
        for r in phases:
            require(points[r], b, e, r, "no visits")
            visits[r].append(points[r])
    return starts, visits


def contains(points, x, y):
    idx = bisect_left(points, x)
    return idx < len(points) and points[idx] <= y


def phase_windows(r, m, period, e, step, color, visits):
    n = len(step)
    origin = (r - e) % m
    if origin + e == 0:
        origin += m
    points = range(origin, n, m)
    labels = [color[x] for x in points]
    edges = [a != b for a, b in zip(labels, labels[1:])]
    diff = [0] * len(points)
    total = good = all_windows = longest = 0
    q = len(visits)
    for left, x in enumerate(points):
        y = x
        for _ in range(period):
            y = step[y]
            if y >= n:
                break
        if y >= n:
            continue
        all_windows += 1
        require(y > x and (y - x) % m == 0 and color[x] == color[y], r, x, y)
        right = left + (y - x) // m
        require(points[right] == y, r, right, y)
        changes = sum(edges[left:right])
        distinct = len(set(labels[left:right + 1]))
        if distinct >= 2:
            require(changes >= distinct, r, x, y, changes, distinct)
        else:
            require(changes == 0, r, x, y)
        # Use actual visits, not merely the presence of the exit colors.
        if not all(contains(orbit, x, y) for orbit in visits):
            continue
        require(changes >= distinct >= q, r, x, y, changes, distinct, q)
        good += 1
        total += changes
        longest = max(longest, y - x)
        # Boundary j separates points[j] and points[j+1].
        diff[left] += 1
        diff[right] -= 1

    require(good > 0, r, "no good windows")
    coverage = list(accumulate(diff))
    require(coverage[-1] == 0 and min(coverage) >= 0, r, "invalid coverage")
    again = sum(mult for mult, change in zip(coverage, edges) if change)
    limit = longest // m
    require(max(coverage) <= limit, r, "multiplicity", max(coverage), limit)
    require(q * good <= total == again <= limit * sum(edges), r, total, again)
    return all_windows, good, sum(edges), total, again, longest, max(coverage), limit


def example(b, h, e, phase):
    D = b - 1
    m = D // (D & -D)
    phases = cycle(phase, m)
    step, color = exits(b, h, e)
    starts, visits = representatives(b, e, m, phases, color)
    print(f"b={b} h={h} n={len(color)} e={e} m={m} period={len(phases)} "
          f"q={len(starts)} starts->exits={sorted((x, z) for z, x in starts.items())}")
    print(" phase  windows   good   edges   changes  recounted   S  max_mult  floor(S/m)")
    summary = [0] * 8
    for r in phases:
        row = phase_windows(r, m, len(phases), e, step, color, visits[r])
        print(f"{r:6} {row[0]:8} {row[1]:6} {row[2]:7} {row[3]:9} {row[4]:10} "
              f"{row[5]:4} {row[6]:9} {row[7]:11}")
        for j in range(5):
            summary[j] += row[j]
        for j in range(5, 8):
            summary[j] = max(summary[j], row[j])
    windows, good, edges, changes, again, S, mult, limit = summary
    require(mult <= limit == S // m, b, "global multiplicity")
    require(len(starts) * good <= changes == again <= edges * limit, b, "total changes")
    print(f" good={good}/{windows}  q*good={len(starts)*good} <= "
          f"{changes} = {again} <= {edges*limit}=edges*floor(S/m)")


if __name__ == "__main__":
    for case in ((4, 7, 32, 1), (6, 6, 80, 1), (7, 6, 80, 1),
                 (8, 5, 80, 3), (10, 5, 80, 1), (12, 3, 0, 1)):
        example(*case)
    print("All finite return-window checks passed.")
