"""Finite illustrations for SingleTarget. The small cutoffs are illustrative.

Use a = D*u as the marking threshold, depths through D*r, T = 3, and
second drift 2. These examples do not check the asymptotic hypotheses.
"""

from collections import defaultdict
from math import gcd

from verify_sparse_control import cycle, digits, require


def example(b, r, u):
    D = b - 1
    m = D // (D & -D)
    P, N, a = b**r, b**(r + u), D * u
    A, Q, T = P - D * r - a, P * N, 3
    d = 2
    tau, rem = divmod(A + 1 - d, D)
    require(rem == 0 and tau > 0)
    Y = ((b + 1) * b**tau - 1) * Q
    require(digits(b, Y) == A and digits(b, Y + Q) == d)

    def s(x):
        return digits(b, x)

    def step(x):
        return x + s(x) + A

    # First exit at 2Q and steps to it in the actual two blocks, e = 0.
    size = 2 * Q + 3 * P
    end = list(range(size))
    steps = [0] * size
    for x in reversed(range(2 * Q)):
        z = step(x) if x < Q else x + s(x - Q) + d
        require(x < z < size)
        steps[x], end[x] = steps[z] + 1, end[z]

    k = a // D + 1
    while b**(k - a // D - 1) < T + 2:
        k += 1
    lags = defaultdict(list)
    cases = matches = 0
    for i in range(1, N - T):
        q = i - 1
        if s(q) > a:
            continue
        c, w = divmod(q, b**k)
        h = s(c)
        require(w + T + 1 < b**k)

        def update(j, y):
            require(-P <= y < P)
            if y < 0:
                z = y + h + s(w + j) - s(-1 - y) - a
            else:
                z = y + s(y) + h + s(w + j + 1) - D * r - a
            require(z == step((i + j) * P + y) - (i + j + 1) * P)
            return z

        inject = set(range(T + 1))
        ends = inject.copy()
        direct = set()
        for j in range(T + 1):
            for y in inject:
                x = (i + j) * P + y
                for _ in range(T - j):
                    x = step(x)
                direct.add(x - (i + T) * P)
            if j < T:
                ends = {update(j, y) for y in ends} | inject
        require(ends == direct)
        for v in range(D * r + 1):
            cases += 1
            xi = pow(2, N - i, m) * (h + s(w) + 1 - v) % m
            z = -1 - v
            for j in range(T):
                require(pow(2, N - i - j, m) * ((i + j) * P + z + A) % m == xi)
                depth = -1 - z
                nu, rem = divmod(1 + s(w + j) - s(w + j + 1), D)
                require(rem == 0)
                rhs = D * (r + nu) - 2 - depth - s(depth)
                z = update(j, z)
                for y in inject:
                    equal = z == update(j, y)
                    require(equal == (y + s(y) == rhs))
                    matches += equal
                if z >= 0:
                    break
            else:
                if z in ends:
                    continue
                z1 = update(0, -1 - v)
                left, right = (i + 1) * P + z1, (i + 1) * P + z1 % m
                require(end[left] == end[right])
                lag = steps[left] - steps[right]
                require(lag % len(cycle(m, xi)) == 0)
                lags[xi].append(lag)
                # Trace a nonzero lag directly on the physical river.
                if lag and not any(lags[xi][:-1]):
                    for start in (left, right):
                        z = Y + start
                        for _ in range(steps[start]):
                            z += s(z)
                        require(z == Y + end[start])

    require(set(lags) == set(range(m)))
    values = [gcd(*lags[xi]) for xi in range(m)]
    require(values == [len(cycle(m, xi)) for xi in range(m)])
    kept = sum(map(len, lags.values()))
    print(f"b={b} cases={cases} one_step={matches} survivors={kept} lag_gcd={values}")


if __name__ == "__main__":
    for model in ((2, 6, 2), (3, 4, 1), (4, 3, 1), (5, 3, 1),
                  (6, 2, 1), (7, 2, 1), (8, 2, 1)):
        example(*model)
