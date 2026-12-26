"""Integer checks for PhaseBridge and PhaseBridgeEntry.

Check the signed translation construction on small arrays and the entire
decreasing recursion on finite tables. Independently check the physical
digit identities at modest sizes. These are not the asymptotic cutoffs.
"""

from collections import Counter

from verify_single_drift import digits, length, order, switch


def F(b, x):
    return x + digits(b, x)


def core(b, j):
    return j // b ** order(b, j)


def translation_check(b, n, tally):
    """Build actual complementary slots, allowing negative coefficients."""
    D = b - 1
    goal = [0] + [D * ((core(b, j) * 7 + 2) % 5 - 2) for j in range(1, n + 1)]
    slots = [(0, 0)]
    for j in range(1, n + 1):
        if j % b == 0:
            continue
        plus, minus = switch(b, j, n)
        earlier = sum(digits(b, j * u) - digits(b, j * w) for u, w in slots)
        count, rem = divmod(goal[j] - earlier, D)
        assert not rem
        slots.extend([(plus, minus) if count > 0 else (minus, plus)] * abs(count))
    l = length(b, max(n, max(max(pair) for pair in slots)))
    B = b**l
    Z = v = 0
    for u, w in slots:
        Z = Z * B**20 + u * B**10 + B**8 - 1 - B**2 * w
        v += 8 * l * D
    assert Z % D == v % D == 0
    for j in range(1, n + 1):
        assert digits(b, j * Z) - v == goal[j]
        tally["signed translations"] += 1


def physical_checks(b, tally):
    """Test the two physical charts separately by direct digit sums."""
    D, e = b - 1, 1
    h = 3
    P, H = b**h, D * h
    for A in (-3, 0, 1, 2, 4):
        d0 = D + (2 - A) % D
        theta, rem = divmod(P - H - A + 1 - d0, D)
        assert not rem and theta > 0
        Y = (b ** (d0 - e) - 1) // D * b**theta * P**2
        assert digits(b, Y - P**2) + e == P - H - A
        for tau in range(6):
            for w in range(4):
                x = Y - tau * P - 1 - w
                y = H - 1 - A - F(b, w) - digits(b, tau)
                assert F(b, x) + e == Y - (tau - 1) * P + y
                assert (x + e - (1 - A - tau - w)) % D == 0
                tally["outer steps"] += 1
            for y in (0, 1, P // 2, P - 1):
                x = Y - tau * P + y
                delta = d0 if tau == 0 else -A - digits(b, tau - 1)
                assert F(b, x) + e == Y - max(tau - 1, 0) * P + F(b, y) + delta
                tally["offset steps"] += 1
        d, lam = d0 + 11, 35
        X = (b ** (d - d0) - 1) // D * b**lam
        for p in (0, 1, b - 1, b**12 - 1, b**lam - 1):
            y = X - 1 - p
            for u in range(4):
                delta = d0 if u == 0 else -A - digits(b, u - 1)
                out = F(b, y) + delta
                assert X - 1 - out == F(b, p) - (d + D * lam - 1) + d0 - delta
                tally["inner steps"] += 1


def pair_indices(b, q, wait):
    j = b ** (q + 1) - 1 - wait
    while j - 1 > b**q + 1:
        if j % b and (j - 1) % b:
            yield j
            j -= 2
        else:
            j -= 1


def check_schedule(b, label, m, A, tally):
    D = b - 1
    d = 1 + D * (220_000 // D)
    d0 = 2 * D + (2 - A) % D
    R = 10 * D + (1 - d0) % D
    table = [(tau, (1 - A - tau - zeta) % m, zeta)
             for tau in (1, 2, 4) for zeta in label]
    ell, eta = len(label), label[0]
    K = ell + 2
    k = {zeta: next(t for t in range(1, ell + 1) if pow(2, t, m) * zeta % m == eta)
         for zeta in label}
    q = 1
    while len(list(pair_indices(b, q, 4))) < len(table):
        q += 1
    pairs = set(list(pair_indices(b, q, 4))[:len(table)])
    n = b ** (q + 1) - 1
    E = D * (K * d // D)
    T = [0] * (n + 1)
    T[b**q + 1] = q * E
    for i in range(q + 1):
        T[b**i] = -E
    r = [R + A + F(b, w) + digits(b, tau) for tau, w, _ in table]
    unassigned = set(range(len(table)))
    carry = None
    for j in range(n, 0, -1):
        assert min(r) >= 0
        if carry is None:
            f = [F(b, z) for z in r]
        else:
            # The intervening integers may have hundreds of thousands of
            # digits. Sum their common prefix symbolically, and compare the
            # same calculation against direct digits at a smaller height.
            C, gamma, lam = carry
            f = []
            for z in r:
                w = z - C
                assert -1 <= w < b**12
                cost = gamma - 1 + D * lam if w == -1 else gamma + digits(b, w)
                small = gamma * b**12 + w
                expected = cost - (D * (lam - 12) if w == -1 else 0)
                assert digits(b, small) == expected
                f.append(z + cost)
            carry = None
        if j in pairs and unassigned:
            a = min(f[i] for i in unassigned)
            group = {i for i, z in enumerate(f) if z == a}
            assert group <= unassigned
            phases = {table[i][2] for i in group}
            assert len(phases) == 1
            lam = k[phases.pop()] * d // D
            gamma = a % D + 1
            C = gamma * b**lam
            assert max(f) < b**lam
            T[j], T[j - 1] = C - 1 - a, gamma - C
            carry = C, gamma, lam
            unassigned.difference_update(group)
            tally["individual carries"] += 1
        for i, (tau, _, zeta) in enumerate(table):
            u = tau - 1 - (n - j)
            assert (r[i] + pow(2, n - j + 1, m) * zeta + max(u, 0)) % m == 0
            if u > 0:
                f[i] += d0 + A + digits(b, u - 1)
            r[i] = f[i] + T[j]
    assert not unassigned
    for j in range(1, n + 1):
        assert T[j] % D == 0 and T[j] == T[core(b, j)]
    for out, (_, _, zeta) in zip(r, table):
        row, pos = K - k[zeta], -1 - out
        assert pos > 0 and abs(pos - row * d) < d // 3
        assert (pos + d - pow(2, n + 1, m) * zeta) % m == 0
        assert (pow(2, -row, m) * (pos + d) - pow(2, n + 1 - K, m) * eta) % m == 0
        tally["corrected arrivals"] += 1


def check_deadlines(tally):
    for b in range(4, 151):
        for A in range(2, b):
            depth = (2 * A - 2).bit_length()
            if 2 * A + 2 * depth > b + 2:
                continue
            nodes = set(range(-A, 0))
            for u in range(1, depth + 1):
                rhs = {z + A + digits(b, u - 1) for z in nodes}
                if not rhs:
                    break
                assert max(rhs) < b + 1
                nodes = {z for z in range(max(rhs) + 1) if F(b, z) in rhs}
            assert not nodes
            tally["excluded deadline cases"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for base in range(4, 18):
        translation_check(base, base + 5, counts)
        physical_checks(base, counts)
        modulus = (base - 1) // ((base - 1) & -(base - 1))
        pending = set(range(1, modulus))
        while pending:
            cycle = [min(pending)]
            while 2 * cycle[-1] % modulus != cycle[0]:
                cycle.append(2 * cycle[-1] % modulus)
            pending.difference_update(cycle)
            check_schedule(base, cycle, modulus, -1 if base % 2 else 2, counts)
    check_deadlines(counts)
    print(dict(counts))
