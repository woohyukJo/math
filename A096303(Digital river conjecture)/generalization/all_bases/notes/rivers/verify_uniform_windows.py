"""Integer examples for simultaneous digit growth and the four-choice switch.

The target residue is just below (b-1)*M modulo b^2*M. The long
translation is M. Run without -O. No floating-point operations are used.
"""

from collections import Counter
from itertools import accumulate
from random import Random


def digit_sum(x, b):
    assert x >= 0
    total = 0
    while x:
        x, r = divmod(x, b)
        total += r
    return total


def exponent(b, lower):
    k, power = 0, 1
    while power < lower:
        k += 1
        power *= b
    return k


def sizes(b, n):
    R = 2 * n + 1
    f = R + 1 + exponent(b, n + 2) + 1
    return R, f


def uniform_switch(b, centers):
    """Build two common shifts with strictly positive digit-sum differences."""
    n = len(centers)
    assert b >= 2 and n > 0 and min(centers) >= 0
    D = b - 1
    R, f = sizes(b, n)
    B, period = b**f, b**(R + 1)
    more, less, place = 0, 0, 1
    changes = [0] * n
    skipped = 0
    for i in range(n):
        # p includes the carry from the chosen lower digits. Both
        # assignments have the same quotient before this slot.
        p = [(x + more) // place for x in centers]
        assert p == [(x + less) // place for x in centers]
        a = (b**R - 1 - p[i]) % period
        for t in range(n + 2):
            v = a + t * period
            if v + 1 < B and all((u + v + 1) % B != 0 for u in p):
                break
        else:
            raise AssertionError("No admissible slot")
        skipped = max(skipped, t)
        assert (p[i] + v) % period == b**R - 1
        for j, u in enumerate(p):
            assert (u + v) // B == (u + v + 1) // B
            diff = digit_sum((u + v) % B, b) - digit_sum((u + v + 1) % B, b)
            assert -1 <= diff <= D * (f - 1) - 1
            if j == i:
                assert diff == D * R - 1
            changes[j] += diff
        more += v * place
        less += (v + 1) * place
        place *= B

    assert 0 <= more < less < B**n
    for j, x in enumerate(centers):
        # Check the two full integers with all original higher digits.
        assert (x + more) // place == (x + less) // place
        assert digit_sum(x + more, b) - digit_sum(x + less, b) == changes[j]
        assert 0 < D * R - n <= changes[j] <= n * (D * (f - 1) - 1)
    return more, less, changes, skipped


def parameters(b, slopes):
    n = len(slopes)
    H = 2 + max(slopes)
    h = 4 * H
    M = b**exponent(b, 100 * b**3 * n * H)
    Q = b**exponent(b, 100 * b**4 * n**2 * M**2)
    return H, h, M, Q


def choose_four(b, c, slopes, k, rng):
    """Sample the target residue exactly, then test the guard conditions."""
    n = len(c)
    D = b - 1
    H, h, M, Q = parameters(b, slopes)
    assert len(slopes) == n and slopes[0] == 0 and 0 <= k < n
    assert all(0 <= x < Q for x in c)
    assert all(u < v for u, v in zip(slopes, slopes[1:]))
    period = b**2 * M
    assert Q % period == 0
    for trial in range(1, 1001):
        v = rng.randrange(Q)
        low = rng.randrange(D * M - h, D * M - H)
        target = rng.randrange(Q // period) * period + low
        u = (target - c[k] - slopes[k] * v) % Q
        a = [x + u + slope * v for x, slope in zip(c, slopes)]
        assert D * M - h <= a[k] % period < D * M - H
        if u + M + h >= Q:
            continue
        if any(w % Q >= Q - H - (M + h) for w in a):
            continue
        if any(w % M >= M - h - H for w in a[:k]):
            continue
        return u, v, trial
    raise AssertionError("Example search exhausted")


def verify_four(b, c, slopes, k, rng):
    H, h, M, Q = parameters(b, slopes)
    u, v, trial = choose_four(b, c, slopes, k, rng)
    assert u + M + h < Q
    tests = 0
    for i, (x, slope) in enumerate(zip(c, slopes)):
        a = x + u + slope * v
        assert a % Q < Q - H - (M + h)
        if i < k:
            assert a % M < M - h - H
        if i == k:
            assert (b - 1) * M - h <= a % (b**2 * M) < (b - 1) * M - H
        carries = range(H + 1) if H <= 80 else {0, 1, H // 2, H - 1, H, rng.randrange(H + 1)}
        for z in carries:
            # Retain the same incoming carry at all four choices.
            values = [x + shift + slope * v + z for shift in (u, u + h, u + M, u + M + h)]
            assert all(w // Q == a // Q for w in values)
            f0, fh, fM, fMh = (digit_sum(w, b) for w in values)
            difference = f0 + fMh - fh - fM
            if i <= k:
                assert difference == (1 - b if i == k else 0)
                tests += 1
    return tests, trial


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks.")
    rng = Random(20261223)
    counts = Counter()
    for b in range(2, 19):
        for n in (1, 2, 5, 10, 16):
            R, f = sizes(b, n)
            B, period = b**f, b**(R + 1)
            boundary = B**n
            enormous = b**(f * n + 150)
            value = rng.randrange(enormous, enormous * b)
            patterns = {
                "zero": [0] * n,
                "identical": [value] * n,
                "max_digits": [enormous - 1] * n,
                "mixed": [rng.randrange(enormous) for _ in range(n)],
                "uneven": [rng.randrange(b**(3 + i * f)) for i in range(n)],
                "blocked": [0] + [B - b**R - a * period for a in range(n - 1)],
            }
            for name, centers in patterns.items():
                more, less, delta, skipped = uniform_switch(b, centers)
                assert less - more == (boundary - 1) // (B - 1)
                if name == "blocked":
                    assert skipped >= n - 1
                counts["switches"] += 1
                counts["max_skipped"] = max(counts["max_skipped"], skipped)
                slopes = list(accumulate(delta, initial=0))[:-1]
                H, h, M, Q = parameters(b, slopes)
                c = {
                    "zero": [0] * n,
                    "identical": [value % Q] * n,
                    "max_digits": [Q - 1] * n,
                    "mixed": [rng.randrange(Q) for _ in range(n)],
                    "uneven": [x % Q for x in centers],
                    "blocked": [(Q - M - i * h) % Q for i in range(n)],
                }[name]
                for k in range(n):
                    checks, trials = verify_four(b, c, slopes, k, rng)
                    counts["targets"] += 1
                    counts["carry_checks"] += checks
                    counts["max_trials"] = max(counts["max_trials"], trials)
                if b == 6 and n == 5 and name in ("identical", "mixed", "blocked"):
                    print(f"{name}: b={b}, n={n}, delta={delta}, slopes={slopes}, H={H}")
    print("All integer checks passed for bases 2..18 and n in {1,2,5,10,16}.")
    print(dict(counts))


if __name__ == "__main__":
    main()
