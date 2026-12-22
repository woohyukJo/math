"""Direct checks for the changing-domain tower argument.

Run with Python 3 and no dependencies. Three small layers replace the very
large tower. They satisfy the entry and width inequalities used in the
proof. All exit maps come from the river itself by reverse dynamic
programming on starting positions, independently of block composition.
A finite example of rank two tests the permutation assertion on two colors.
"""

from collections import Counter


def require(test, *context):
    if not test:
        raise AssertionError(context)


def direct(s, d, k, b):
    """First exit at b**k for every point of that block."""
    width = b**k
    out = bytearray(width)
    for x in reversed(range(width)):
        y = x + s[x] + d
        out[x] = y - width if y >= width else out[y]
    return out


def colors(xs):
    """Canonical numbering of a partition by order of first occurrence."""
    ids = {}
    return tuple(ids.setdefault(x, len(ids)) for x in xs)


def permutation(xs, ys):
    """Match the fibers and return the actual map of their exit labels."""
    require(len(xs) == len(ys) and colors(xs) == colors(ys), "fibers disagree")
    return dict(zip(xs, ys))


def check(b):
    D = b - 1
    m = D
    while m % 2 == 0:
        m //= 2
    label = set()
    u = 1 % m
    while u not in label:
        label.add(u)
        u = 2 * u % m

    # Exponents 4 and 5 are seams. The next larger domain also fits
    # below the first child boundary at each seam.
    last = 6
    drifts = range(1, 34)
    H0 = 2 * (max(drifts) + D * last) + 1
    H1 = H0 + 16
    H2 = 3 * b**4
    H = (H0, H1, H2)
    require(2 * (max(drifts) + D * last) < H0 < H1 < b**4, "first seam")
    require(H1 < H2 < b**5, "second seam")
    require(max(drifts) + D * last < 256, "byte storage")

    s = bytearray(b**last)
    for x in range(1, len(s)):
        s[x] = s[x // b] + x % b
    exits = {(d, k): direct(s, d, k, b) for d in drifts for k in (4, 5, 6)}
    counts = Counter()

    def starts(d, height):
        return [x for x in range(height) if (x + d) % m in label]

    def column(d, k, height):
        return tuple(exits[d, k][x] for x in starts(d, height))

    def rank(d, k, height):
        return len(set(column(d, k, height)))

    for k, lo, high in ((4, H0, H1), (5, H1, H2)):
        for d in drifts:
            old = column(d, k, lo)
            wider = column(d, k, high)
            require(wider[:len(old)] == old, b, d, k, "domain restriction")
            require(set(old) <= set(wider), b, d, k, "image inclusion")
            if len(set(old)) == len(set(wider)):
                require(set(old) == set(wider), b, d, k, "seam image")
                require(colors(wider)[:len(old)] == colors(old), b, d, k, "seam colors")
                counts["flat seams"] += 1
            else:
                counts["strict seams"] += 1

            # The second child receives an actual overshoot of the first.
            # Its rank on the smaller domain bounds the entire parent.
            if d + 1 in drifts:
                xs = starts(d, high)
                child1 = [exits[d, k][x] for x in xs]
                require(all(x < lo and (x + d + 1) % m in label for x in child1),
                        b, d, k, "second child input")
                child2 = [exits[d + 1, k][x] for x in child1]
                parent = column(d, k + 1, high)
                # Before suppression of any duplicates, test the entire
                # composition on the larger input set. All later pieces
                # receive offsets at most the small-domain bound.
                if d + D in drifts:
                    composite = child2
                    for digit in range(2, b):
                        require(max(composite) < lo, b, d, k, digit, "small domain")
                        composite = [exits[d + digit, k][x] for x in composite]
                    require(tuple(composite) == parent, b, d, k, "full parent output")
                    counts["exact compositions"] += 1
                require(len(set(zip(child2, parent))) == len(set(child2)),
                        b, d, k, "second child exit determines parent exit")
                require(len(set(parent)) <= len(set(child2)) <= rank(d + 1, k, lo),
                        b, d, k, "rank across seam")
                counts["rank bridges"] += 1

            # At fixed J the last child has the same exit offset.
            if d + D in drifts:
                child = set(column(d + D, k, lo))
                parent = set(column(d, k + 1, high))
                require(parent <= child, b, d, k, "last child image")
                if len(parent) == len(child):
                    require(parent == child, b, d, k, "common terminal set")
                    counts["common images"] += 1

    # Changing domains and exponents must give the same global colors
    # on overlaps whenever no rank changes along the chain.
    for d in drifts:
        cells = ((4, H0), (4, H1), (5, H1), (5, H2), (6, H2))
        tables = [column(d, k, h) for k, h in cells]
        for left in range(len(tables)):
            source = tables[left]
            for right in range(left + 1, len(tables)):
                dest = tables[right]
                if len(set(dest)) != len(set(source)):
                    break
                permutation(source, dest[:len(source)])
                counts["partition agreements"] += 1
                if right == 4 and left == 0:
                    counts["global agreements"] += 1

    # First test every one-digit prefix directly, without assuming the
    # global domain extends as far as that prefix. The global test below
    # imposes the additional domain condition.
    for k in (4, 5):
        for d in drifts:
            parent = set(column(d, k + 1, H0))
            for u in range(1, b):
                if d + u not in drifts:
                    continue
                local = column(d + u, k, H0)
                if len(parent) != len(set(local)):
                    continue
                xs = starts(d + u, H0)
                shifted = [exits[d, k + 1][u * b**k + x] for x in xs]
                require(set(shifted) == parent, b, d, k, u, "shifted palette")
                permutation(local, shifted)
                # A full-rank image of the preceding child is an actual
                # transversal of the second child's partition.
                if u == 1:
                    prev = set(column(d, k, H0))
                    if len(prev) == len(parent):
                        require({exits[d + 1, k][x] for x in prev} == set(local),
                                b, d, k, "transversal")
                        counts["transversals"] += 1
                counts["prefix bijections"] += 1
                if len(parent) > 1:
                    counts["nontrivial prefix bijections"] += 1

    for d in drifts:
        for u in (1, 2):
            if d + u not in drifts:
                continue
            # The row at exponent 6 colors all of [0,H2). Each translated
            # input here is in that domain, including its label restriction.
            global_colors = column(d, last, H2)
            local = column(d + u, 4, H0)
            r = len(set(local))
            if len(set(global_colors)) != r or rank(d, last, H0) != r:
                continue
            xs = starts(d + u, H0)
            shifted = [u * b**4 + x for x in xs]
            require(all(z < H2 and (z + d) % m in label for z in shifted),
                    b, d, u, "global prefix domain")
            mapping = permutation(local, [exits[d, last][z] for z in shifted])
            require(set(mapping.values()) == set(global_colors), b, d, u, "global palette")
            counts["global prefix bijections"] += 1
    # Test both extensions with k=5. Use first exits at b**6 to
    # number the parts. For the top child, the translated exit is
    # the actual parent exit, so no continuation past it is needed.
    width = b**5
    for d in drifts:
        for t in range(1, b):
            drift = d + t
            height = drift + D * last
            r = rank(d, 5, height)
            if rank(d, 6, height) != r:
                continue
            if drift not in drifts or rank(drift, 5, height) != r:
                continue
            if rank(drift, 6, height) != r:
                continue
            small = starts(drift, height)
            left = exits[drift, 6]
            right = exits[d, 6]
            sigma = permutation([left[x] for x in small],
                                [right[t * width + x] for x in small])
            if t < D:
                if drift + 1 not in drifts or rank(drift + 1, 5, height) != r:
                    continue
                stop = width
                key = "full suffix"
            else:
                if drift + D not in drifts or rank(drift + D, 4, height) != r:
                    continue
                stop = width - b**4
                key = "carry suffix"
            checked = 0
            for x in range(stop):
                if (x + drift) % m in label:
                    require(sigma[left[x]] == right[t * width + x],
                            b, d, t, x, "prefix extension")
                    checked += 1
            counts[key] += 1
            counts["extended positions"] += checked
            if r > 1:
                counts["nontrivial extensions"] += 1
    require(counts["global agreements"] and counts["global prefix bijections"],
            b, "no global test")
    print("base", b, "domains", H, dict(counts))
    return counts


if __name__ == "__main__":
    totals = sum((check(b) for b in (4, 6, 7)), Counter())
    require(totals["strict seams"] > 0, "no non-flat seam tested")
    require(totals["nontrivial prefix bijections"] > 0, "no nontrivial colors tested")
    require(totals['full suffix'] and totals['carry suffix'], "missing extensions")
    require(totals['nontrivial extensions'], "missing multicolor extension")
    print("All checks passed.", dict(totals))
