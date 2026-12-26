"""Arithmetic tests and a width-b^2 upper-certificate search."""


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


def piece(b, A, p, cap):
    """Largest periodic word for k=2 with upper error ceiling cap, if any."""
    D, L = b - 1, b**2
    assert p % (D // odd_part(D)) == 0 and 0 <= p < D
    assert 0 <= cap < L
    s = [digits(x, b) for x in range(2 * L)]
    first = cap - (cap + A - 1 - p) % D
    rotation = pow(2, L, D)
    while first >= -L:
        e, phase, cells = first, p, []
        while True:
            z, word = L + e, []
            for u in range(L):
                word.append(z - L)
                z += s[z] + A - 1 - s[u]
                ceiling = 2 * L + cap if u + 1 == L else min(2 * L - 1, L + u + 1 + cap)
                if z > ceiling:
                    z = ceiling - (ceiling - z) % D
                if z < 0:
                    return None
            e = z - 2 * L
            if e < -L:
                return None
            cells.append(word)
            phase = phase * rotation % D
            if phase == p:
                break
        assert e <= first
        if e == first:
            return cells
        first = e
    return None


def check_piece(b, A, p, cap, cells):
    D, L = b - 1, b**2
    assert p * pow(2, len(cells) * L, D) % D == p
    for q, word in enumerate(cells):
        y0 = cells[(q + 1) % len(cells)][0]
        phase = p * pow(2, q * L, D) % D
        for u, y in enumerate(word):
            assert -L <= y < L and y <= u + cap
            assert (y - u + A - 1) % D == phase
            phase = phase * 2 % D
            out = word[u + 1] if u + 1 < L else L + y0
            cost = A - digits(u, b)
            lhs = F(y, b) if y >= 0 else y + 2 * D - 1 - digits(-1 - y, b)
            assert out <= lhs + cost
            for actual in (1, b, b**2):
                assert actual * L + out <= F(actual * L + y, b) + A - digits(actual * L + u, b)


def check_bound():
    pairs = losses = sharp = 0
    for b in range(4, 31):
        D, W = b - 1, b**2
        for d in range(1, W + 1, D):
            assert F(d, b) <= W + 1
        for ell in (1, 2, b + 1, b + 2, b + 3, b + 4, b + 7):
            B = b**ell
            for r in range(min(B, 2 * b)):
                U = B - 1 - r
                for z in range((-r - 2) % D, 3 * b, D):
                    x = B + z
                    assert (U - x) % D == 1
                    gap = F(U, b) - F(x, b) - 1
                    assert gap == D * ell - 3 - F(r, b) - F(z, b)
                    if gap > W:
                        assert gap >= W + D and ell >= b + 4
                        losses += 1
                    pairs += 1
            if ell == b + 4:
                assert F(B - 1 - (D - 2), b) - F(B, b) - 1 == W + D
                sharp += 1
    return pairs, losses, sharp


def check_charts():
    before = after = 0
    for b in range(4, 25):
        D = b - 1
        for ell in (b + 4, 2 * b + 9):
            K, B = D * ell, (b + 1) * b**ell
            for v in (-1, 0, 1):
                T = (b + 1) * b ** (ell - v)
                for A in (-b // 8, 0, b // 5):
                    a = A + 1
                    for u in (1, 2, b, K, 3 * b * K):
                        for z in (0, 1, b, K):
                            pos = B - 1 - (F(B + z, b) + a - digits(T - u, b))
                            assert pos == D * (ell - v) - a - 2 - F(z, b) - digits(u - 1, b)
                            neg = B - 1 - (F(B - 1 - z, b) + a - digits(T - u, b))
                            assert neg == F(z, b) - a - D * v - digits(u - 1, b)
                            before += 2
                    for i in (0, 1, b, K):
                        for y in (-K, -2, -1, 0, b, K):
                            direct = F(B + y, b) + a - digits(T + i, b) - B
                            local = F(y, b) if y >= 0 else K - 2 - F(-1 - y, b)
                            assert direct == local + a - digits(i, b)
                            after += 1
    return before, after


def check_certificates():
    found = absent = cells_count = 0
    for b in range(4, 24):
        D, L = b - 1, b**2
        m = odd_part(D)
        cap = L // 3
        seen = set()
        for p in range(D // m, D, D // m):
            if p in seen:
                continue
            d = p
            while d not in seen:
                seen.add(d)
                d = d * pow(2, L, D) % D
            for A in (-D, 0, b // 3 + 1):
                cells = piece(b, A, p, cap)
                if cells is None:
                    absent += 1
                    continue
                check_piece(b, A, p, cap, cells)
                found += 1
                cells_count += len(cells)
    assert found and absent
    return found, absent, cells_count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Local pairs, losses, sharp depths", check_bound())
    print("Before and after the matched clock", check_charts())
    print("Finite searches with and without a piece, cells", check_certificates())
