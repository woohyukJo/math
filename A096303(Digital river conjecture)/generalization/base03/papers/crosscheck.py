"""Alternative finite checks for Ternary.tex. Self-contained Python 3.10+."""
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run with assertions enabled")


@lru_cache(None)
def weight(n):
    assert n >= 0
    # s_3(n) = n - 2 * (floor(n/3) + floor(n/9) + ...).
    w = n
    while n:
        n //= 3
        w -= 2*n
    return w


def f(n):
    return n + weight(n)


def max_f(n):
    # A smaller input first differs at a positive digit. The best choice
    # for this digit is one less, with a suffix consisting entirely of 2s.
    best = f(n)
    p = 1
    while p <= n:
        if (n // p) % 3:
            best = max(best, f(n - n % p - 1))
        p *= 3
    return best


g = [max_f(n) for n in range(3**11 + 1)]


def comparisons():
    for h, c, size, bound, cap in ((512,1,243,804,1395), (512,2,6561,1395,8474),
                                  (2200,1,729,2302,2979), (4096,0,81,6583,6636)):
        for high in (0,1):
            # Use actual full clock indices.
            x = bound
            for j in range(size):
                x = max(h, g[x] + c - weight((high+1)*size - j - 1))
                assert x <= cap
            assert not high or x <= bound
    for h, length, cap in ((48,729,93), (512,6561,768)):
        x = h
        for t in range(length):
            x = max(h, g[x] - weight(t))
            assert x <= cap
        assert x == h
    print("comparison words OK")


def carries():
    # Track X = max(0,R-1), using the shifted update and bound directly.
    weights = [weight(i) for i in range(8192)]
    for k in range(5,4096):
        x = top = 0
        a = 2*k-3
        for j in range(2*k-1,-1,-1):
            x = max(0, max(a, g[x]-1)-weights[j])
            top = max(top,x)
        assert top > 0 and top+1 < 4*k
        if g[top] >= 2*k:
            assert g[g[top]-2*k] <= 2*k-4

    # Test even more than the loss window: all strict pairs below 3**5.
    for i in range(243):
        for y in range(i+1,243):
            size = 1
            while i//(3*size) != y//(3*size):
                size *= 3
            boundary = (i//size+1)*size
            x = y
            for t in range(i, boundary+2):
                x = f(x)+1-weight(t)
                assert x >= 0
                if x >= t+1:
                    break
            else:
                raise AssertionError((i,y))
    print("carry and local return checks OK")


def endpoint():
    # Work in physical coordinates with prefix 1. No signed shift or
    # recurrence on the offset is used here.
    m = 177147
    x = m-1
    peak = x
    for t in range(m,2*m):
        excess = max_f(x) + 1 - weight(t)
        x = min(t, excess)
        peak = max(peak,x)
    assert x-m == 59047
    print("endpoint", x-m)


def terminal():
    # Follow each start separately, joining a previously proved tail.
    known = {(6522,2068)}
    for start in range(-1094,6637):
        t, y = 19683, start
        path = []
        while (t,y) not in known:
            assert t > 6522, (start,t,y)
            path.append((t,y))
            t -= 1
            if y < 0:
                y = 2186-f(-y-1)-weight(t)
            else:
                y = f(y)-weight(t)
        known.update(path)
    print("signed starts", 6637+1094, "distinct transitions", len(known)-1)


def handoff():
    # A sanity check on the notation of the additional handoff, not a premise.
    for x in range(129):
        while x < 3**9:
            x = f(x)+64
        assert x == 3**9+11
    print("handoff E(9,64) = 11 on [0,128]")


if __name__ == "__main__":
    comparisons()
    carries()
    endpoint()
    terminal()
    handoff()
