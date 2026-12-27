"""Small finite cutoff tests. All bounds beyond enumeration are proved in the notes."""
from collections import Counter


def digit_sum(x, b):
    value = 0
    while x:
        x, d = divmod(x, b)
        value += d
    return value


def terminal_list(N, b):
    return [x for x in range(max(0, N-(b-1)*max(1, N.bit_length())), N+1)
            if x+digit_sum(x, b) > N]


def decomposition(N, b):
    if N <= 0:
        return []
    B, a = 1, 0
    while B*b <= N:
        B *= b
        a += 1
    r = N-B
    limit = (b-1)*a-1-r
    left = [B-1-z for z in range(limit) if z+digit_sum(z, b) < limit]
    return left[::-1]+[B+x for x in decomposition(r-1, b)]+[N]


def runs(xs):
    best = trailing = 0
    prev = -7
    for x in xs:
        trailing = 1+trailing if x == prev+1 else 1
        prev = x
        best = max(best, trailing)
    return best, trailing


def component_counts(N, b, e):
    # Direct finite paths, independent of the terminal decomposition.
    final = set()
    for z in range(int(e == 0), N+1):
        x = z
        while True:
            y = x+digit_sum(x, b)+e
            if y > N:
                break
            x = y
        final.add(x)
    return sorted(final)


def next_bound(x, b, lim, extra=0):
    a = (x+extra+2)//(b-1)
    if a > lim.bit_length():
        return lim+1
    return x+1+b**a


def check(b, lim, results):
    D = b-1
    E, longest = [], []
    last = {}
    best = {}
    for n in range(lim+1):
        xs = terminal_list(n, b)
        assert xs == decomposition(n, b)
        results["cut decompositions"] += 1
        E.append(len(xs))
        c, t = runs(xs)
        longest.append((c, t))
        last[E[-1]] = n
        best[c, t] = n
        if n > 100:
            continue
        for e in range(7):
            z = component_counts(n, b, e)
            expected = (decomposition(n-e, b)+list(range(n-e+1, n+1))
                        if n >= e else list(range(n+1)))
            assert z == expected
            results["truncated orbits"] += 1
            if n >= e:
                c0, t0 = longest[n-e]
                assert runs(z) == (max(c0, t0+e), t0+e)
                assert len(z) == e+E[n-e]
    M = 0
    for k in range(max(E)+1):
        if k:
            M = next_bound(M, b, lim)
        if M > lim:
            break
        assert M == max(v for q, v in last.items() if q <= k)
        assert terminal_list(M, b) == list(range(M-k+1, M+1))
        assert max(x+digit_sum(x, b) for x in range(M-k+1)) == M
        results["last cutoffs"] += 1
    for k in range(max(E)+1):
        G = max(x+digit_sum(x, b) for x in range(k+1))
        A = 0
        for j in range(k+1):
            if j:
                A = next_bound(A, b, lim, G)
            if A > lim:
                break
            assert A == max(v for (c, t), v in best.items() if c <= k and t <= j)
            assert longest[A][1] == j
            results["two run lengths"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    for base in range(2, 25):
        check(base, 4000, stats)
    decimal = [0]
    for _ in range(7):
        decimal.append(next_bound(decimal[-1], 10, 10**15))
    assert decimal == [0, 2, 4, 6, 8, 19, 120, 10**13+121]
    print("decimal", decimal)
    print(dict(stats))
