"""Finite coordinate checks for SpatialCompression and EntryExponent.

Small cutoffs are used to exercise the local identities. If the asymptotic
bounds are unavailable, keep the original input as its own record.
"""
from collections import Counter


def s(n, b):
    assert n >= 0
    out = 0
    while n:
        n, r = divmod(n, b)
        out += r
    return out


def trial(b, n, a, i, counts):
    M, D = b**n, b - 1
    K = D + 2
    marked = D
    rec = set()
    for x in range(M):
        counts["inputs"] += 1
        initial = (i, x)
        if s(x, b) < K:
            rec.add(initial)
            continue
        j, T = x, 1
        while s(j // b, b) >= K:
            j //= b
            T *= b
        assert j * T <= x < (j + 1) * T
        assert K <= s(j, b) < K + D
        if T <= i + 1:
            rec.add(initial)
            continue
        t, w = i, x
        while t < T and j * T <= w < (j + 1) * T:
            z = w - j * T
            nxt = w + s(w, b) + a - s(t, b)
            assert nxt - j * T == z + s(z, b) + a + s(j, b) - s(t, b)
            assert s(t, b) <= s(i, b) + s(t - i, b)
            w = nxt
            t += 1
            counts["initial cell steps"] += 1
        if w < j * T:
            counts["early losses"] += 1
            rec.add(initial)
            continue
        pivot = (j + 1) * T
        if t < T and s(t, b) > marked:
            t0 = t
            while s(t0, b) > marked:
                t0 -= 1
            while t < T and s(t, b) > marked and -T < w - pivot < T:
                assert s(t, b) == marked + s(t - t0, b)
                nxt = w + s(w, b) + a - s(t, b)
                if w >= pivot:
                    y = w - pivot
                    assert nxt - pivot == y + s(y, b) + a + s(j + 1, b) - s(t, b)
                    counts["positive excess"] += 1
                else:
                    v = pivot - 1 - w
                    assert pivot - 1 - nxt == v + s(v, b) - a - s(j, b) - s(T - 1 - t, b)
                    counts["deficit"] += 1
                w = nxt
                t += 1
            if not -T < w - pivot < T:
                counts["left the test cells"] += 1
                rec.add(initial)
                continue
        check = x
        for l in range(i, t):
            assert check >= 0
            check += s(check, b) + a - s(l, b)
        assert w == check and w >= 0 and t <= M
        rec.add((t, w))
    counts["distinct records"] += len(rec)


def endpoints(b, n, counts):
    M = b**n
    for j in range(b**3):
        for t in (0, 1, M // 2, M - 1):
            assert s(j * M + t, b) == s(j, b) + s(t, b)
            assert s(j + 1, b) <= s(j, b) + 1
            w = 3 * b + j % b
            a = 1 - j % 3
            x = w + s(w, b) + a - s(j * M + t, b)
            assert x == w + s(w, b) + a - s(j, b) - s(t, b)
            counts["clock tests"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for b, n in ((2, 11), (3, 7), (4, 6), (5, 5), (7, 4), (10, 3)):
        for a in (-2, 0, 2):
            for i in (0, 1, 2):
                trial(b, n, a, i, counts)
        endpoints(b, n, counts)
    print(dict(counts))
    assert counts["positive excess"] and counts["deficit"]
