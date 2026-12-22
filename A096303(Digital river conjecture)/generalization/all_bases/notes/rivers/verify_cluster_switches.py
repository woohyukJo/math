"""Exact examples of a paired digit switch for several fixed starts.

The first main pattern X is the target. A single pair of drift assignments
works for the entire list of centers. We test all indices 1..n and do not
assume that a different center is unaffected at or after the target time.
Run without -O. All approximations and distance comparisons are exact.
"""

from collections import Counter
from fractions import Fraction
from math import factorial, gcd, isqrt
from random import Random

from verify_unit_switches import approximation, capacity, digit_sum, select


def least_prime(k):
    assert k > 1
    return next((p for p in range(2, isqrt(k) + 1) if k % p == 0), k)


def excluded_primes(b, n, N, centers):
    """Extra primes to avoid at rational targets, at most one per neighbor."""
    data = approximation(b, n, N, centers[0])
    if data is None:
        return set()
    _, q = data
    P = N**8
    radius = 3 * n * (N**3 + 2)
    assert 2 * radius * n**4 < P  # At most one qualifying rational.
    bad = set()
    for y in centers[1:]:
        nearest = Fraction(y, P).limit_denominator(n**2)
        u, Q = nearest.numerator, nearest.denominator
        if abs(y * Q - P * u) <= radius * Q and q % Q:
            bad.add(least_prime(Q // gcd(Q, q)))
    assert len(bad) < len(centers)
    return bad


def close_to_cut(Y, i, numerator, denominator, P, radius):
    """Distance of Y + i*u_* from P times an integer is at most radius."""
    period = P * denominator
    r = (Y * denominator + i * numerator) % period
    return min(r, period - r) <= radius * denominator


def choose(b, n, j, centers):
    """Return the common P and endpoints, target q or None, and search cost."""
    k = len(centers)
    assert 2 <= k <= 4
    N = capacity(b, n)
    assert all(0 <= x < N**17 for x in centers)
    forbidden = excluded_primes(b, n, N, centers)
    if not (1 <= j <= n and gcd(j, b * factorial(k)) == 1
            and all(j % p for p in forbidden)):
        raise ValueError("The index has a forbidden factor or is outside [1,n].")

    X = centers[0]
    data = approximation(b, n, N, X)
    if data is not None:
        p, q = data
        P, left, right, q0, tries = select(b, n, N, X, j)
        assert q0 == q and P == N**8
        delta = N**3
        a = ((p + q * delta - 1) // (q * delta) + tries) * delta
        numerator, denominator = (q * a - p) * P, q * j
        assert numerator // denominator == left + delta
        for Y in centers[1:]:
            assert all(not close_to_cut(Y, i, numerator, denominator, P, n * (delta + 2))
                       for i in range(1, j))
        return P, left, right, q, tries

    P, delta = N**12, N
    unit = P * N**3
    first = (X + unit - 1) // unit
    numerators = [(first + t) * unit - X for t in range(1, j + 1)]
    bad = set()
    for Y in centers[1:]:
        contacts = {}
        for i in range(1, j):
            avoid = {t for t, u in enumerate(numerators)
                     if close_to_cut(Y, i, u, j, P, n * (delta + 2))}
            if avoid:
                contacts[i] = avoid
                assert len(avoid) == gcd(i, j)
                assert len(avoid) * least_prime(j) <= j
                bad.update(avoid)
        assert len(contacts) <= 1
    assert len(bad) < j
    t = next(t for t in range(j) if t not in bad)
    center = numerators[t] // j
    return P, center - delta, center + delta, None, t + 1


def shared_guard(G, patterns, n, start):
    for t in range(G):
        v = (start + t) % G
        if all((a + i * v) % G < G - n - 1
               for a in patterns for i in range(1, n + 1)):
            return v
    raise AssertionError("No common guard")


def verify(b, n, j, centers, rng):
    """Directly compare sums in the full integers, including the filler."""
    N = capacity(b, n)
    G, S = N**2, N**17
    L = S * G**2
    P, left, right, q, tries = choose(b, n, j, centers)
    assert 0 <= left < right < right + P * b * N < S
    assert S % (P * N**3) == 0
    lower = [rng.randrange(G) for _ in centers]
    upper = [rng.randrange(G) for _ in centers]
    lower[-1], upper[0] = G - 1, G - 1
    v = shared_guard(G, lower, n, 0)
    V = shared_guard(G, upper, n, rng.randrange(G))

    def block(u):
        return v + G * (u + S * V)

    old = (block(left + P * N), block(right + P * b * N))
    new = (block(right + P * N), block(left + P * b * N))
    filler = b**7

    def insert(pair, digits):
        a, m, h = digits
        return a + filler * (pair[0] + L * (m + filler * (pair[1] + L * h)))

    digits = [rng.randrange(filler) for _ in range(3)]
    d0, d1 = insert(old, digits), insert(new, digits)
    changed = []
    for index, (a, C, A) in enumerate(zip(lower, centers, upper)):
        packet = a + G * (C + S * A)
        x = insert((packet, packet), [rng.randrange(filler) for _ in range(3)])
        for i in range(1, n + 1):
            z = (a + i * v) // G
            assert z == (a + i * v + i) // G
            bottom, top = C + i * left + z, C + i * right + z
            count = top // P - bottom // P
            first, second = x + i * d0, x + i * d1
            assert first % filler == second % filler
            assert (first // (filler * L)) % filler == (second // (filler * L)) % filler
            assert first // (filler * L)**2 == second // (filler * L)**2
            diff = digit_sum(second, b) - digit_sum(first, b)
            if i < j:
                assert count == 0 and diff == 0
            if index == 0:
                active = i == j if q is None else i % j == 0 and (i // j - 1) % q == 0
                assert count == int(active) and diff == (b - 1) * int(active)
                if active:
                    assert (top // P) % (N**3) == 0
                if j < i < 2 * j:
                    assert diff == 0
                if diff:
                    changed.append(i)
    assert changed[0] == j
    return q, tries, changed


def obstacles(n, N, j, k):
    """Each neighbor excludes a different early choice of the separated shift."""
    P = N**12
    X = P // (n + 1)
    unit = P * N**3
    first = (X + unit - 1) // unit
    i = j // least_prime(j)
    return [X] + [(-((i * ((first + t) * unit - X)) // j)) % P
                  for t in range(1, k)]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    rng = Random(10037)
    stats, examples = Counter(), {}
    # Include composite target times divisible by neither 2 nor 3.
    for b, n in [(b, 13) for b in range(2, 15)] + [(6, 25), (12, 35)]:
        N = capacity(b, n)
        P, M = N**8, N**12
        for k in (2, 3, 4):
            q = next(d for d in range(2, n + 1) if gcd(d, b) == 1)
            patterns = [
                [rng.randrange(N**17) for _ in range(k)],
                [M // q + 1] + [P // (q * p) + 1 for p in (5, 7, 11)[:k-1]],
                [0] + [P // p for p in (5, 7, 11)[:k-1]],
                [N**17 - 1] * k,
            ]
            for j in range(1, n + 1):
                if gcd(j, b * factorial(k)) != 1:
                    continue
                tests = patterns.copy()
                if j > 1:
                    tests.append(obstacles(n, N, j, k))
                for centers in tests:
                    bad = excluded_primes(b, n, N, centers)
                    if any(j % p == 0 for p in bad):
                        stats["excluded"] += 1
                        continue
                    q0, tries, changed = verify(b, n, j, centers, rng)
                    branch = "separated" if q0 is None else "rational"
                    stats[branch] += 1
                    stats[f"{k}_centers"] += 1
                    if j > n // 2:
                        stats["isolated"] += 1
                    if j > 1 and least_prime(j) < j:
                        stats["composite_index"] += 1
                    if q0 is None and k == 4 and tries == 4 and j > n // 2:
                        examples.setdefault("avoid_three", (b, n, j, bad, changed))
                    if q0 is not None and len(bad) == 3 and k == 4 and j > 1:
                        examples.setdefault("sieve_three", (b, n, j, bad, changed))
                    if j == 25 and q0 is None and k == 4 and tries == 4:
                        examples.setdefault("composite", (b, n, j, bad, changed))
    print("All eligible switches passed.")
    print(dict(stats))
    for name, (b, n, j, bad, changed) in examples.items():
        print(f"{name}: b={b}, n={n}, j={j}, excluded primes={sorted(bad)}, "
              f"changed target indices={changed}")


if __name__ == "__main__":
    main()
