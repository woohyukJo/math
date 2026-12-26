"""Finite checks for ExactLiftDeadline.md. The reverse size bound is external."""


def digits(x, b):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def F(x, b):
    return x + digits(x, b)


def odd_part(d):
    while d % 2 == 0:
        d //= 2
    return d


def radius(b, n):
    return 3 * (b - 1) * n // 2


def signed_step(y, u, b, a, n):
    if y >= 0:
        return F(y, b) + a - digits(u, b)
    return (b - 1) * n + a - 2 - F(-1 - y, b) - digits(u, b)


def tail_clock_one(y, b, a, M, phases):
    D = b - 1
    return any((a - 2 - r) % M in phases and (2 * r + y + 2 - a) % D == 0
               for r in range(D))


def signed_pass(y, u, b, a, n, k, j, strict=False, tail=False):
    L, S = b**k, b ** (k + j)
    while u < S:
        if y < 0 and -1 - y >= b**n:
            return False
        y = signed_step(y, u, b, a, n)
        u += 1
        if y >= L:
            return True
        if tail and y < 0 and u < S:
            return True
    return not (strict and n == k) and L - 1 - y <= radius(b, k)


def test_signed_table(b, a, k, j, M, phases, N, strict=False):
    """Check the finite update table only, given (6) and the cutoff (8).

    Return the first failing (depth, clock, signed height) or None. The
    marker 'tail' describes the reduced test for all depths >= N.
    """
    assert N > k >= 1 and j >= 0
    for n in range(k, N):
        for y in range(-1 - radius(b, n), b**k):
            if (y + a - 1) % M in phases:
                if not signed_pass(y, 0, b, a, n, k, j, strict):
                    return (n, 0, y)
    for u in (0, 1):
        for y in range(b**k):
            if u == 0:
                allowed = (y + a - 1) % M in phases
            else:
                allowed = tail_clock_one(y, b, a, M, phases)
            if allowed and not signed_pass(y, u, b, a, N, k, j, tail=True):
                return ("tail", u, y)
    return None


def check_cuts():
    signed = drops = reverse = 0
    for b in range(4, 20):
        D, k = b - 1, 2
        for j in (0, 1, 2):
            S, L = b ** (k + j), b**k
            for n in range(k, k + 3):
                X = (b + 1) * b**n
                T = b**j * X
                for a in (-3, 0, D // 2, D):
                    for y in (-b**n, -L, -2, -1, 0, L // 2, L - 1):
                        for u in (0, 1, S // 2, S - 1):
                            direct = F(X + y, b) + a - digits(T + u, b)
                            output = signed_step(y, u, b, a, n)
                            assert direct == X + output
                            assert (output - (u + 1) + a - 1 -
                                    2 * (y - u + a - 1)) % D == 0
                            signed += 1
                    for u in (1, 2, b, b ** (n + j) - 1, b ** (n + j)):
                        for z in (0, 1, b, b**n, D * b**n - 1):
                            out = F(X + z, b) + a - digits(T - u, b)
                            r = D * (n + j) - a - 2 - F(z, b) - digits(u - 1, b)
                            assert X - 1 - out == r
                            drops += r >= 0
                        for r in (0, 1, b, b**n - 1):
                            out = F(X - 1 - r, b) + a - digits(T - u, b)
                            assert X - 1 - out == F(r, b) + D * j - a - digits(u - 1, b)
                            reverse += 1
    return signed, drops, reverse


def check_tail():
    samples = witnessed = bounces = 0
    for b in range(4, 14):
        D, m = b - 1, odd_part(b - 1)
        if m == 1:
            continue
        k, L = 1, b
        for j in (0, 1):
            for a in (-1, 1, D):
                for M in {D, m}:
                    phases = set(range(M // m, M, M // m))
                    n = 256
                    depth = 0
                    while b**depth < radius(b, n) + 2:
                        depth += 1
                    assert L + D * (k + j) + abs(a) + 4 + D * depth <= D * n // 16
                    for y in range(L):
                        expected = tail_clock_one(y, b, a, M, phases)
                        seen = False
                        for r in range(2 * D * n, 2 * D * n + D):
                            if (a - 2 - r) % M not in phases:
                                continue
                            nn, rem = divmod(F(r, b) + y + 2 - a, D)
                            if rem:
                                continue
                            assert nn >= n and r <= radius(b, nn)
                            assert signed_step(-1 - r, 0, b, a, nn) == y
                            seen = True
                            assert signed_pass(-1 - r, 0, b, a, nn, k, j) == (
                                signed_pass(y, 1, b, a, nn, k, j, tail=True))
                        assert expected == seen
                        witnessed += seen
                        assert signed_pass(y, 0, b, a, n, k, j) == (
                            signed_pass(y, 0, b, a, n, k, j, tail=True))
                        samples += 1
                    for r in range(radius(b, n) + 1):
                        y1 = signed_step(-1 - r, 0, b, a, n)
                        if y1 < 0:
                            assert signed_step(y1, 1, b, a, n) >= L
                            bounces += 1
    assert min(samples, witnessed, bounces) > 0
    return samples, witnessed, bounces


def check_outer_cells():
    count = 0
    for b in range(4, 20):
        D, k = b - 1, 3
        W = b ** (k - 1)
        for A in (-1, 0, D // 4):
            for n in range(k, k + 4):
                for u in (0, 1, b - 1, W // b, W - 1):
                    for z in (0, 1, W // 2, W - 1):
                        lower = signed_step(z - W, u, b, A + 1, n)
                        assert lower + W == F(z, b) + A + D * (n - k + 1) - digits(u, b)
                        upper = signed_step(z + D * W, u, b, A + 1, n)
                        assert upper - D * W == F(z, b) + A + D + 1 - digits(u, b)
                        count += 2
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Signed updates, actual falls, reverse updates", check_cuts())
    print("Tail starts, clock-one witnesses, two-step recoveries", check_tail())
    print("Outer cell identities", check_outer_cells())
