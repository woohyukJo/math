"""Finite examples of linear entry windows and a subsequent carry.

The selected parameters illustrate the identities and coalescence only.
They do not test the constants of an infinite-range theorem.
"""


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def digits(b, x):
    check(x >= 0)
    total = 0
    while x:
        x, z = divmod(x, b)
        total += z
    return total


def example(b, r, c, h, W, d):
    D = b - 1
    m = D // (D & -D)
    P, N = b**r, b**(r - c)
    Q, A = N * P, P - D * (r - c) + h
    tau, rem = divmod(A + 1 - d, D)
    check(0 <= h < D and 0 < d and tau > 0 and rem == 0)
    U = ((b**d - 1) // D) * b**tau - 1
    Y = U * Q
    check(digits(b, U) == A and digits(b, U + 1) == d)
    members = {}
    offsets = {}
    branches = [0, 0]
    count = 0
    for i in range(N // 2 + 1):
        for y in range(-W, W):
            X = i * P + y
            if X < 0:
                continue
            x, z = X, y
            n = N - i
            for row in range(i, N):
                check(x == row * P + z and 0 <= x < Q and -P <= z < P,
                      b, i, y, row, x, z)
                if z >= 0:
                    branches[0] += 1
                    z += digits(b, z) + digits(b, row) - D * (r - c) + h
                else:
                    branches[1] += 1
                    v = -1 - z
                    v += digits(b, v) - D * c - h - digits(b, row - 1)
                    z = -1 - v
                x += digits(b, x) + A
                check(x == (row + 1) * P + z, b, row, "signed update")
            check(x == Q + z and 0 <= z <= 20 * r, b, i, y, z)
            phase = pow(2, n, m) * (X + A) % m
            check(phase == (z + d) % m, b, X, z)
            members.setdefault(phase, []).append((i, X, z))
            offsets.setdefault(phase, set()).add(z)
            count += 1

    # Use one common number of additional steps for every phase.
    states = {a: set(zs) for a, zs in offsets.items()}
    extra = 0
    while any(len(zs) > 1 for zs in states.values()):
        check(extra < 100, "no common time found", b, r, c)
        states = {a: {z + digits(b, z) + d for z in zs} for a, zs in states.items()}
        check(all(max(zs) < Q for zs in states.values()), "next block exhausted")
        extra += 1
    check(extra > 0 and min(branches) > 0)
    # Independently follow the original zero-drift map on actual integers.
    def physical(point, steps):
        z = Y + point
        for n in range(steps + extra):
            check((z < Y + Q) == (n < steps), b, "physical crossing")
            z += digits(b, z)
        return z

    lags = []
    for a, group in members.items():
        target = Y + Q + min(states[a])
        i, X, _ = group[0]
        j, Z, _ = group[-1]
        check(physical(X, N - i) == physical(Z, N - j) == target, b, a)
        check((N - i + extra) - (N - j + extra) == j - i)
        lags.append(j - i)
    check(max(lags) > 0)
    print(f"b={b} r={r} c={c} h={h} A={A} d={d} tau={tau} Q={Q} W={W} "
          f"i=0..{N//2} starts={count} max_offset={max(map(max, offsets.values()))} "
          f"extra={extra} phase_offsets={dict(sorted((a, sorted(v)) for a,v in offsets.items()))} "
          f"physical_lags={lags}")
    return count, 2 * len(lags)


if __name__ == "__main__":
    cases = ((2, 5, 1, 0, 4, 7), (3, 4, 1, 0, 4, 6), (3, 4, 0, 1, 4, 11),
             (4, 5, 2, 0, 4, 5), (5, 3, 1, 0, 4, 10), (6, 2, 1, 0, 4, 2),
             (8, 2, 1, 0, 4, 2))
    results = [example(*args) for args in cases]
    print(f"Passed {sum(n for n, _ in results)} starts and "
          f"{sum(n for _, n in results)} direct physical paths.")
