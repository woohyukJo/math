"""Finite rising-edge and first-exit checks. Run with plain Python 3.

An edge is identified by its left endpoint; its right endpoint is m
units later. Spacing of falls is tested within each phase. A color
records the first value >= Q, without any later meeting assumption.
"""

from bisect import bisect_right
from collections import Counter
from itertools import accumulate


def require(test, *context):
    if not test:
        raise AssertionError(context)


def label_table(m):
    labels = []
    for x in range(m):
        r, representative = 2 * x % m, x
        while r != x:
            representative = min(r, representative)
            r = 2 * r % m
        labels.append(representative)
    return labels


def threshold(b, d, m):
    # Compute 1+floor(log_b(d+3m)) exactly.
    length, power = 1, b
    while power <= d + 3 * m:
        power *= b
        length += 1
    return 2 * d + 3 * m + (b - 1) * length


def experiment(b, d, k):
    D, Q = b - 1, b**k
    J = d + D * k
    require(1 <= d and J < Q)
    m = D // (D & -D)
    cutoff = threshold(b, d, m)
    labels = label_table(m)

    def label(x):
        return labels[(x + d) % m]

    digit = [0] * Q
    for x in range(1, Q):
        digit[x] = digit[x // b] + x % b
    step = [x + digit[x] + d for x in range(Q)]
    color = [None] * Q
    for x in reversed(range(Q)):
        t = step[x]
        color[x] = t if t >= Q else color[t]

    rising, falling = set(), []
    previous = {}
    first_rise = {}
    block = b**2 if D <= 2 * m else b
    for x in range(Q - m):
        require(label(x) == label(x + m), "edge label", b, d, k, x)
        jump = step[x + m] - step[x]
        changed = color[x] != color[x + m]
        if jump > 0:
            require(jump in (m, 2 * m), "rise size", b, d, k, x, jump)
            if changed:
                rising.add(x)
                first_rise.setdefault(label(x), x)
        elif jump < 0:
            require(x // block != (x + m) // block, "missing carry", b, d, k, x)
            phase = x % m
            if phase in previous:
                require(x - previous[phase] > 2 * m, "fall spacing", b, d, k, x)
            previous[phase] = x
            if changed and x >= d + 2 * m and x + 2 * m < Q:
                falling.append(x)
        else:
            require(not changed, "zero jump", b, d, k, x)

    # For each source progression take the running maximum of T_d.
    # Binary search then returns the *first* crossing, even if the
    # subsequent values cease to be monotone.
    maxima = [list(accumulate(step[r::m], max)) for r in range(m)]
    neighbor, preimage = {}, {}
    for y in falling:
        nearby = [x for x in (y - m, y + m) if color[x] != color[x + m]]
        if nearby:
            require(all(x in rising for x in nearby), "neighbor sign", b, d, k, y)
            payer, record = nearby[0], neighbor
        else:
            # 2*(x+d) = y+d (mod m), and m is odd.
            r = ((m + 1) // 2 * (y + d) - d) % m
            seq = maxima[r]
            j = bisect_right(seq, y)
            require(0 < j < len(seq), "missing preimage", b, d, k, y)
            payer, record = r + (j - 1) * m, preimage
            left, right = step[payer], step[payer + m]
            require(seq[j - 1] <= y < right and payer < y, b, d, k, y, payer)
            require(left in (y - m, y) and right in (y + m, y + 2 * m),
                    "bad preimage endpoints", b, d, k, y, left, right)
            require(color[payer] == color[left] == color[y] and
                    color[payer + m] == color[right] == color[y + m],
                    "preimage colors", b, d, k, y, payer)
        require(payer in rising and label(payer) == label(y), "payer", b, d, k, y)
        require(payer not in record, "double charge", b, d, k, payer, y)
        record[payer] = y
    require(len(neighbor) + len(preimage) == len(falling) <= 2 * len(rising),
            b, d, k, "total charges")

    # For each label record when its second color first enters [0,B).
    # The rank exceeds one exactly when second[label] < B.
    first, second = {}, {}
    for x, col in enumerate(color):
        a = label(x)
        if col != first.setdefault(a, col):
            second.setdefault(a, x)
    counts = Counter()
    for a, z in second.items():
        payer = first_rise.get(a)
        # Include every larger admissible domain, not just the natural J.
        for B in range(max(J, cutoff + 1), Q):
            if z < B:
                require(payer is not None and payer + m < B + m,
                        "extended witness", b, d, k, a, B)
                counts["extended"] += 1
                counts["natural extended"] += int(B == J)
            if z < B - m:
                require(payer is not None and payer + m < B,
                        "inner witness", b, d, k, a, B)
                counts["inner"] += 1
                counts["natural inner"] += int(B == J)
    counts["neighbor"] = len(neighbor)
    counts["preimage"] = len(preimage)
    counts["both"] = len(neighbor.keys() & preimage.keys())
    print(f"b={b:2} d={d:2} k={k} m={m:2} J={J:3} threshold={cutoff:3} "
          f"rises={len(rising):4} charged={len(falling):4} "
          f"neighbors={len(neighbor):4} preimages={len(preimage):3} "
          f"both={counts['both']:3}")
    if J > cutoff:
        for a, z in sorted(second.items()):
            if z < J:
                x = first_rise[a]
                palette = {color[t] for t in range(J) if label(t) == a}
                print(f"  label={a} rank={len(palette)} rising=({x},{x+m}) "
                      f"exits=({color[x]},{color[x+m]}) "
                      f"rank([0,J-m))>1={z < J-m}")
    return counts


if __name__ == "__main__":
    cases = ((2, 81, 13), (3, 79, 8), (4, 45, 7), (5, 57, 6),
             (6, 49, 6), (7, 43, 5), (8, 1, 5), (9, 81, 4),
             (10, 1, 4), (13, 69, 4), (25, 5, 2), (33, 24, 2),
             (41, 1, 2), (49, 12, 2), (57, 1, 2), (73, 1, 2))
    total = Counter()
    for case in cases:
        total.update(experiment(*case))
    for key in ("neighbor", "preimage", "natural extended", "natural inner"):
        require(total[key] > 0, "missing finite witness", key)
    print("All finite rising-edge checks passed.", dict(total))
