"""Independent exact integer checks for the speed and launch lemmas.

These checks do not prove the separate Delay or Join hypotheses.
"""
from itertools import accumulate


def s(x):
    assert x >= 0
    value = 0
    while x:
        x, r = divmod(x, 6)
        value += r
    return value


F = [x+s(x) for x in range(7776)]
G = list(accumulate(F, max))


def reverse():
    for first, last, v, digit in ((2, 5, 20, 7), (6, 12, 54, 10), (13, 25, 120, 12),
                                  (26, 50, 244, 15), (51, 99, 489, 16)):
        assert G[v] <= v+9 and max(s(x) for x in range(v+1)) <= digit
        for m in range(first, last+1):
            assert 5*m-6 <= v < 6**(m+1) and v+2*digit < 10*m+15
    v = 63
    for t in reversed(range(36)):
        v = max(36, G[v]-1-s(t))
        assert v <= 63


def lower(c, i, q):
    x = 0
    for t in range(i, 38):
        z = x+(t+1-c-q-x) % 5
        x = min(F[z:F[z]+1:5])+c-s(t)
        q = 2*q % 5
        assert x >= 0
        if x >= 216:
            return t+1
    raise AssertionError((c, i, q))


def upper(floor, count, q):
    v = peak = floor
    for i in range(count):
        # Enumerate the whole residue, without using a monotonicity lemma.
        v = max(F[(i-3-q) % 5:max(v, floor)+1:5])+4-s(i)
        q = 2*q % 5
        peak = max(peak, v)
    return peak, v


def tail(x):
    for t in range(2, 432):
        assert 0 <= x < 2592
        x += s(x)+4-s(t)
        if x >= 2592:
            return t+1, x
    raise AssertionError("no crossing")


def land(ell):
    h = 6**ell+11
    p = 6**h
    q = p//6
    d = p-5*h-4

    def check(i, w, j, z):
        x = (i+1)*p-1-w
        for _ in range(i, j):
            x += s(x)+d
        assert x == (j+1)*p-1-z

    check(q-14, 0, q, 7)
    check(q-6, 6, q, 9)
    check(2*q-1, 7, 2*q+1, 11)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    reverse()
    print("latest lower hits", [max(lower(c, i, q) for i in range(3) for q in range(1, 5))
                                for c in range(4, 8)])
    for q in (2, 3):
        peak, end = upper(110, 216, q)
        assert peak <= 1346 and end <= 1325
        assert max(upper(29, 2, q)) <= 47
        print("upper phase", q, peak, end)
    for r, target in [(1, (427, 2598)), (2, (419, 2592))]:
        assert {tail(x) for x in range(r, 61, 5)} == {target}
    for ell in (3, 4):
        land(ell)
    delta = (7, 6, 4, 5, 7, 6, -1, 5, 7, 6, 4, 5)
    x = 7
    for i in range(36):
        assert x == 6*i+delta[i % 12] and x < 216
        x += s(x)+3-s(i)
    assert x == 223
    print("all 24 terminal starts, two sample landings and three periods checked")
