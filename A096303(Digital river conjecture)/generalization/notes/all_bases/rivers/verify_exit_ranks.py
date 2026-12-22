"""Exact finite exit ranks in arbitrary bases, using shared subblocks.

All arguments are finite integers. The stopping rule certifies a rank
at one boundary. It does not establish eventual coalescence for all
starting positions in any base.
"""


def cycles(b):
    m = b - 1
    while m % 2 == 0:
        m //= 2
    label = [-1] * m
    count = 0
    for r in range(m):
        if label[r] != -1:
            continue
        t = r
        while label[t] == -1:
            label[t] = count
            t = 2 * t % m
        count += 1
    return label, count


def exits(b, lo, hi, k):
    """Yield (level, map list) from the first full-size block up to k.

    Each row acts on 0..H-1, indexed from drift lo. All levels have
    exactly enough drifts to produce the requested final rows lo..hi.
    """
    if not (b >= 2 and 1 <= lo <= hi and k > 0):
        raise ValueError((b, lo, hi, k))
    D = b - 1
    H = hi + D * k
    width, level = 1, 0
    while width < H:
        width *= b
        level += 1
    if level > k:
        raise ValueError("Final boundary is too small for the entry set")
    last = hi + D * (k - level)
    digits = [0] * width
    for x in range(1, width):
        digits[x] = digits[x // b] + x % b
    base = [x + digits[x] for x in range(width)]
    rows = []
    for d in range(lo, last + 1):
        row = [0] * width
        for x in reversed(range(width)):
            y = base[x] + d
            row[x] = row[y] if y < width else y - width
        rows.append(row[:H])
    yield level, rows
    # Each higher row factors through its first child. If many starts
    # agree there, evaluate all later children on that image only.
    while level < k:
        level += 1
        nxt = []
        for i in range(len(rows) - D):
            first = rows[i]
            unique = list(set(first))
            values = unique
            for j in range(i + 1, i + b):
                child = rows[j]
                values = [child[v] for v in values]
            table = dict(zip(unique, values))
            nxt.append([table[v] for v in first])
        rows = nxt
        yield level, rows


def depth(b, d):
    """4*ceil(log_b d)+4 with integer arithmetic."""
    k = 0
    while b**k < d:
        k += 1
    return 4*k + 4


def verify(b, d, k):
    from exit_oracle import exit_vector
    for level, rows in exits(b, d, d, k):
        pass
    if level != k or len(rows) != 1:
        raise ArithmeticError((b, d, k))
    values = rows[0]
    J = d + (b - 1)*k
    if len(values) != J or min(values) < 0 or max(values) >= J:
        raise ArithmeticError((b, d, k, "range"))
    if values != exit_vector(b, d, k):
        raise ArithmeticError((b, d, k, "inconsistent exits"))
    lab, tau = cycles(b)
    m = len(lab)
    target = {}
    for x, value in enumerate(values):
        label = lab[(x+d) % m]
        if lab[(1+value+d) % m] != label:
            raise ArithmeticError((b, d, k, "label", x))
        if target.setdefault(label, value) != value:
            raise ArithmeticError((b, d, k, "two exits", label, x))
    if len(target) != tau or len(set(values)) != tau:
        raise ArithmeticError((b, d, k, "rank"))
    return J, tau


if __name__ == "__main__":
    d = 256
    entries = labels = 0
    for b in range(2, 65):
        k = depth(b, d)
        size, count = verify(b, d, k)
        entries += size
        labels += count
        print(f"base={b:2} d={d} k={k} inputs={size} labels={count}", flush=True)
    print(f"Two algorithms agree on {entries} inputs across 63 bases and {labels} labels.")
