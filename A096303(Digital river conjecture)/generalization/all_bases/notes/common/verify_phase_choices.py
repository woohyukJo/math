"""Finite checks for the transition and endpoint formulas of PhaseChoices."""
from collections import Counter
from itertools import product


def simulate(cutoffs, counts):
    g, top = len(cutoffs), max(cutoffs)
    # Current index and whether the path is already small on a maximal set.
    states = {(r, False) for r in range(g)}
    for c in range(top, min(cutoffs) - 1, -1):
        after = set()
        for r, small in states:
            if small:
                assert cutoffs[r] == top and c < top
                after.add((r, True))
                continue
            assert cutoffs[r] <= c
            if cutoffs[r] < c:
                after.add((r, False))
            elif c == top:
                after.add((r, True))  # initial small alternative
            # Allow any number of resets until the first maximal set.
            for k in range(1, g + 1):
                j = (r + k) % g
                assert cutoffs[j - 1] <= c
                if cutoffs[j] == top:
                    after.add((j, True))
                    break
                assert cutoffs[j] < c
                after.add((j, False))
            else:
                raise AssertionError("maximal set was not reached")
        counts["block transitions"] += len(after)
        states = after
    assert all(small and cutoffs[r] == top for r, small in states)


def digit_sum(n, b):
    out = 0
    assert n >= 0
    while n:
        n, r = divmod(n, b)
        out += r
    return out


def signs(b, counts):
    D = b - 1
    m = D
    while m % 2 == 0:
        m //= 2
    P, h = b**3, 3
    for A in (1, 2, D):
        d = P - D * h - A
        for c in range(A - b + 3, A + 1):
            N = (A - c + 2) * P
            C = 1 - c
            for t in (1, 2, b, P // 2):
                i = N - 1 - t
                for w in (-b, -1, 0, 2, P - 1):
                    X = (i + 1) * P - 1 - w
                    p = -pow(2, -i, m) * (X + d) % m
                    y = -1 - w
                    tag = pow(2, t, m) * (y - t + C + 2) % m
                    assert (-tag - pow(2, N - 1, m) * p) % m == 0
                    if w < 0:
                        yp = y + digit_sum(y, b) + C - digit_sum(t - 1, b)
                    else:
                        yp = y + D * h + C - digit_sum(w, b) - digit_sum(t, b)
                    xp = X + digit_sum(X, b) + d
                    assert xp == (i + 2) * P + yp
                    ii = i + 1 - int(yp < -P)
                    pp = -pow(2, -ii, m) * (xp + d) % m
                    assert pp == p * (2 if ii == i else 1) % m
                    counts["coordinate steps"] += 1
                    counts["repetitions"] += ii == i


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for g in range(1, 11):
        for mask in product((0, 1), repeat=g):
            if not any(mask):
                continue
            a = [0 if v else -next(i for i in range(1, g) if mask[k - i])
                 for k, v in enumerate(mask)]
            simulate(a, counts)
            counts["cycles"] += 1
    for b in range(4, 21):
        signs(b, counts)
    assert counts["repetitions"]
    print(dict(counts))
