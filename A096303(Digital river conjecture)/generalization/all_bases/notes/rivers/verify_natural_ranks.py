"""Finite checks of natural-domain exit ranks by direct orbit iteration.

Run with Python 3.8+ and no dependencies. The tested heights are small,
but each domain contains every integer from 0 through d+(b-1)*k-1.
Different colors mean different first exits at this particular boundary.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations


def require(test, *context):
    if not test:
        raise AssertionError(context)


def canonical(values):
    """Encode a partition independently of the names of its exit colors."""
    ids = {}
    return tuple(ids.setdefault(value, len(ids)) for value in values)


def experiment(b, limit, max_d):
    D = b - 1
    m = D // (D & -D)
    counts = Counter()

    def label(z):
        start = z % m
        w = (2 * start) % m
        rep = start
        while w != start:
            rep = min(w, rep)
            w = (2 * w) % m
        return rep

    cycles = sorted({label(x) for x in range(m)})
    digits = bytearray(b**limit)
    for x in range(1, len(digits)):
        digits[x] = digits[x // b] + x % b

    def first_exit(d, Q, x):
        # Actual T_d steps, without a block recursion or a rank lemma.
        require(d >= 1 and 0 <= x < Q <= len(digits), b, d, Q, x)
        while x < Q:
            x += d + digits[x]
        return x - Q

    @lru_cache(maxsize=None)
    def table(d, k):
        J, Q = d + D * k, b**k
        require(1 <= d and J <= Q, b, d, k, J, Q)
        data = {a: [] for a in cycles}
        for x in range(J):
            z = first_exit(d, Q, x)
            a = label(x + d)
            require(0 <= z < J and label(z + d + 1) == a, b, d, k, x, z)
            data[a].append(z)
        return data

    def psi(k):
        return k + (b**k + 1) // D

    def second_child(d, k, n, cycle, expected):
        Q = b**k
        J = d + D * k
        end = d - 1 + D * n
        require(end <= Q + J, b, d, k, n, "entry width")
        outputs = []
        for x in range(end):
            if label(x + d - 1) != cycle:
                continue
            offset = first_exit(d - 1, Q, x) if x < Q else x - Q
            require(offset < J and label(offset + d) == cycle,
                    b, d, k, n, x, "second child input")
            middle = first_exit(d, Q, offset)
            require(middle in table(d, k)[cycle], b, d, k, n, x, "child image")
            entry = 2 * Q + middle
            outputs.append(first_exit(d - 1, b**n, entry)
                           if entry < b**n else entry - b**n)
        require(outputs == expected, b, d, k, n, "second child continuation")

    def ranks(d, k, a):
        original = table(d, k)[a]
        rank = len(set(original))
        equal = []
        # Stop expanding psi once its value covers the finite test range.
        upper = k
        for s in range(1, min(d - 1, limit - k) + 1):
            if upper < limit:
                upper = psi(upper)
            for n in range(k + s, min(upper, limit) + 1):
                new = table(d - s, n)[a]
                current = len(set(new))
                require(current <= rank, "rank", b, d, k, a, s, n, rank, current)
                counts["ranks"] += 1
                counts["two"] += int(s == 2)
                counts["multiple"] += int(current > 1)
                if s == 1:
                    if n == upper:
                        require(n == psi(k), b, d, k, n)
                        second_child(d, k, n, a, new)
                        counts["endpoint"] += 1
                    if current == rank:
                        equal.append(n)

        # For drift d-1 and a fixed label, natural domains are nested
        # in the same order, so restriction is an initial list segment.
        for n, larger in combinations(equal, 2):
            small = table(d - 1, n)[a]
            restricted = table(d - 1, larger)[a][:len(small)]
            require(canonical(small) == canonical(restricted),
                    "partition", b, d, k, a, n, larger)
            counts["partitions"] += 1
            if rank >= 2:
                if counts["multicolor partitions"] == 0:
                    print(f"  equal ranks b={b} d={d} k={k} label={a} "
                          f"n={n},{larger} rank={rank}")
                counts["multicolor partitions"] += 1

    def last_child(d, k, t, n):
        Q = b**k
        a = d - D * t
        J = d + D * k
        start = (b**t - 1) * Q
        cut = b**(k + t)
        require(a > 0 and a + D * n == start + J <= cut < b**n, b, d, k, t)
        parent = table(a, n)
        for phase in cycles:
            original = table(d, k)[phase]
            image = set(original)
            # Recompute every parent trajectory at the intermediate
            # boundary as well as at its final boundary.
            halfway = {first_exit(a, cut, x) for x in range(start + J)
                       if label(x + a) == phase}
            require(halfway == image, "intermediate", b, d, k, t, phase)
            lifted = {first_exit(a, b**n, cut + z) for z in image}
            require(lifted == set(parent[phase]), "lift", b, d, k, t, phase)
            counts["lifts"] += 1
            counts["multicolor lifts"] += int(len(image) >= 2)
            print(f"  last child b={b} d={d} k={k} t={t} a={a} n={n} "
                  f"label={phase}: {sorted(image)} -> {sorted(lifted)}")

    for k in range(1, limit):
        Q = b**k
        for d in range(2, min(max_d, Q - D * k) + 1):
            for phase in cycles:
                ranks(d, k, phase)
            for t in range(1, (d - 1) // D + 1):
                n = k + t + (b**t - 1) * Q // D
                if n > limit:
                    break
                last_child(d, k, t, n)

    print(f"b={b:2} m={m} up to b^{limit}={b**limit}: "
          f"ranks={counts['ranks']}, s=2 checks={counts['two']}, "
          f"psi endpoints={counts['endpoint']}, partitions={counts['partitions']}")
    return counts


if __name__ == "__main__":
    total = Counter()
    for parameters in ((2, 15, 22), (3, 12, 7), (4, 7, 22), (5, 8, 7),
                       (6, 6, 12), (7, 5, 12), (8, 5, 12), (9, 5, 12), (10, 5, 12)):
        total.update(experiment(*parameters))
    for key in ("endpoint", "two", "multiple", "multicolor partitions", "multicolor lifts"):
        require(total[key] > 0, "missing coverage", key)
    print("All finite checks passed.", dict(total))
