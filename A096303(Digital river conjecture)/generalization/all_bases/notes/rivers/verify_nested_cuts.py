"""Tests of the recodings in NestedCuts.md.

Short clocks test identities, not the asymptotic high/low cost estimates.
In particular the decoding test first checks independent finite barriers.
"""
from random import Random
from verify_sparse_threshold import digit_sum as s


def cut(c, b, n):
    k, r = divmod(c, b - 1)
    F = b ** (n - k - 1)
    return b ** n - (b - r) * F, F


def clocks():
    count = 0
    for b in range(2, 12):
        n, L = 5, 3
        for c in range((b - 1) * L + 1):
            start, length = cut(c, b, n)
            assert cut(c + 1, b, n)[0] == start + length
            assert start + 2 * length <= b ** n
            for t in range(b ** n - start):
                assert s(start + t, b) == c + s(t, b)
                count += 1
    return count


def barriers():
    rng = Random(53294)
    count = 0
    for b in range(3, 38):
        D, h, n = b - 1, 15, 23
        for j in range(1, 7):
            V = b ** (h - j)
            for _ in range(21):
                A = V * rng.randrange(b ** j)
                c = s(A, b)
                T, length = cut(c, b, n)
                delta = rng.randint(-b, b)
                for t in (0, 1, length, b ** n - T - 1):
                    z = rng.randrange(V)
                    v = A + z
                    out = v + s(v, b) + 1 - delta - s(t + T, b)
                    new = z + s(z, b) + 1 - delta - s(t, b)
                    assert out == A + new
                    assert (v - T - t - delta - (z - t - delta)) % D == 0
                    B = A + V
                    y = B - 1 - v
                    gain = D * n + delta - 1 - s(B - 1, b)
                    assert B - 1 - out == y + s(y, b) + gain - s(b ** n - 1 - T - t, b)
                    x = rng.randrange(b ** h)
                    assert s(B + x, b) - s(B, b) <= s(x, b)
                    assert s(B, b) <= c + 1
                    count += 1
    return count


def decode(start_data, b, R):
    """Uses the sampled depths only, without reading the terminal value."""
    A, powers = 0, []
    for v in start_data:
        x = v - A
        if x < R:
            return A, powers
        p = R
        while b * p <= x:
            p *= b
        powers.append(p)
        A += p
    raise AssertionError("decoding did not stop")


def trajectories():
    tested = eligible = moves = rejected = 0
    for b in range(3, 13):
        D = b - 1
        h = 7 if b <= 4 else 6 if b <= 7 else 5
        n, L = h - 2, 2
        N, P, R = b ** n, b ** h, b ** (h - L)
        sums = [0] * P
        for i in range(1, P):
            sums[i] = sums[i // b] + i % b
        cuts = [cut(c, b, n)[0] for c in range(D * L + 1)]
        for delta in range(b + 1):
            d = P - D * h - 1 + delta
            for v0 in range(1, P, max(1, P // 24)):
                path = [v0]
                for t in range(N):
                    v = path[-1]
                    w = v + sums[v] + 1 - delta - sums[t]
                    if not 0 < w < P:
                        break
                    path.append(w)
                if len(path) != N + 1 or not path[-1] % R:
                    continue
                tested += 1
                U = path[-1] // R * R
                # Exact finite analogues of no fall below an attained
                # grid level and no late rise through a low-weight level.
                if max(path) >= U + R:
                    rejected += 1
                    continue
                suffix_min = path.copy()
                for i in range(N - 1, -1, -1):
                    suffix_min[i] = min(path[i], suffix_min[i + 1])
                if any(suffix_min[cuts[max(0, sums[z] - 1)]] <= z for z in range(R, U + 1, R)):
                    rejected += 1
                    continue
                recovered, powers = decode([path[i] for i in cuts], b, R)
                assert recovered == U and len(powers) == sums[U]
                assert powers == sorted(powers, reverse=True)
                assert all(powers.count(p) <= D for p in set(powers))
                eligible += 1
                A = 0
                for c, p in enumerate(powers):
                    x = path[cuts[c]] - A
                    assert p < x < b * p
                    for j in range(cuts[c + 1] - cuts[c]):
                        assert x == path[cuts[c] + j] - A
                        x += sums[x] + 1 - delta - sums[j]
                    assert x - p == path[cuts[c + 1]] - A - p
                    A += p
                    moves += 1
                for t in (0, N // 2, N - 1):
                    X = (t + 1) * P - 1 - path[t]
                    assert X + s(X, b) + d == (t + 2) * P - 1 - path[t + 1]
    assert tested == eligible + rejected and moves > 0 and rejected > 0
    return tested, eligible, rejected, moves


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Clock positions", clocks())
    print("Translated comparisons", barriers())
    print("Paths, passing barriers, outside test, decoded units", trajectories())
