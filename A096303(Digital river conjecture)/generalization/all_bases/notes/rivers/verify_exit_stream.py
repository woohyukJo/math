"""Consecutive power exits, with finite checks for ExitStream and LinearExits."""

from collections import Counter

from verify_exit_ranks import cycles, exits


def digit_sum(x, b):
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def level_map(b, e, k):
    """Return the exact map on V_k when all the children fit."""
    D = b-1
    if b < 2 or e < 0 or k < 2 or e+D*(k+1) > b**(k-1):
        raise ValueError("Use a larger exponent for whole-child tables")
    J = e+D*(k-1)
    current = {J-1-r-digit_sum(r, b) for r in range(J)}
    current = {v for v in current if v >= 0}
    for level, rows in exits(b, e+1, e+D, k):
        if level == k-1:
            for row in rows[:D]:
                current = {row[v] for v in current}
        if level == k:
            mapping = {v: v for v in current}
            for row in rows:
                mapping = {v: row[w] for v, w in mapping.items()}
            return mapping
    raise AssertionError("Missing level")


def first_exit(b, e, k, x):
    """Evaluate an individual start by child exits, allowing skipped children."""
    if b < 2 or e < 0 or k < 0 or x < 0 or x+e == 0:
        raise ValueError("Invalid input")
    powers = [1]
    for _ in range(k):
        powers.append(b*powers[-1])
    if x >= powers[k]:
        return x-powers[k]
    memo = {}
    stack = []
    key = e, k, x
    while True:
        if key not in memo:
            d, i, x = key
            if i <= 1:
                while x < powers[i]:
                    x = 2*x+d
                memo[key] = x-powers[i]
            else:
                t, r = divmod(x, powers[i-1])
                stack.append((key, t))
                key = d+t, i-1, r
                continue
        off = memo[key]
        while stack:
            parent, t = stack.pop()
            d, i, _ = parent
            skips, r = divmod(off, powers[i-1])
            t += 1+skips
            if t < b:
                stack.append((parent, t))
                key = d+t, i-1, r
                break
            off = (t-b)*powers[i-1]+r
            memo[parent] = off
        else:
            return off


def direct(b, e, k, bound):
    """Independent point-by-point dynamic program from the top of the interval."""
    size = b**k
    assert 0 < bound <= size
    table = [0]*size
    for x in range(size-1, -1 if e else 0, -1):
        y = x+e+digit_sum(x, b)
        table[x] = table[y] if y < size else y-size
    return table[int(e == 0):bound]


def check_maps(b, e, first, last, counts):
    lab, num = cycles(b)
    m, D = len(lab), b-1

    def label(v):
        return lab[(e+1+v) % m]

    trial = first
    marked = None
    prev = None
    for k in range(first, last+1):
        g = level_map(b, e, k)
        starts = b**(k-1)
        vec = direct(b, e, k, starts)
        assert set(vec) == set(g)
        if prev is not None:
            assert set(prev.values()) <= set(g)
        assert len({label(v) for v in g}) == num
        assert all(label(v) == label(w) for v, w in g.items())
        assert all(0 <= v < e+D*k for v in g)
        for x in {int(e == 0), starts//2, starts-1}:
            assert first_exit(b, e, k, x) == vec[x-int(e == 0)]
        full = direct(b, e, k+1, starts)
        assert [g[v] for v in vec] == full
        if marked is None:
            marked = set(g)
        marked = {g[v] for v in marked}
        original = full[:b**(trial-1)-int(e == 0)]
        assert marked == set(original)
        success = len(marked) == num
        counts["successful trials" if success else "pending trials"] += 1
        if success:
            trial = k+1
            marked = None
        prev = g
        counts["starts"] += len(vec)
        counts["levels"] += 1


def check_common(b, counts):
    D, bound = b-1, 24
    for a in range(1, 2*D+2):
        vec = None
        for k in range(3, 6):
            if b**(k-1) < bound or a+D*k > bound:
                continue
            old = vec
            vec = direct(b, a, k, bound)
            if old is not None:
                assert len(set(vec)) <= len(set(old))
                if len(set(vec)) == len(set(old)):
                    next_child = {first_exit(b, a+1, k-1, v) for v in old}
                    assert len(next_child) == len(set(old))
                    counts["unchanged ranks"] += 1
                else:
                    counts["drops"] += 1
            for a0 in range(a, 0, -D):
                n = k+(a-a0)//D
                natural = {first_exit(b, a0, n, x) for x in range(a0+D*n)}
                assert natural <= set(vec)
                counts["common domains"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for b in range(2, 14):
        for e in (0, 1, 2*b+1):
            k = 2
            while b**(k-1) < e+(b-1)*(k+1):
                k += 1
            last = k
            while b**(last+2) <= 120000:
                last += 1
            check_maps(b, e, k, last, counts)
        check_common(b, counts)
    for b in range(2, 15):
        for e in (0, b**4+5):
            for k in range(1, 5):
                vec = direct(b, e, k, b**k)
                for x in range(int(e == 0), b**k):
                    assert first_exit(b, e, k, x) == vec[x-int(e == 0)]
                    counts["including skips"] += 1
    print(dict(counts))
