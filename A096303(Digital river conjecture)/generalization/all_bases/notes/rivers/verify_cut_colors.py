"""Check the one-step cut criterion on finite exit colorings.

For n=b**h, the color of z in [1,n) is the first orbit point >=n.
This only compares orbits up to their first exits. A cut removes K
integers from each end of the inclusive interval [x,T(x)].
"""


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def digit_sum(b, x):
    result = 0
    while x:
        x, digit = divmod(x, b)
        result += digit
    return result


def warp(b, x):
    """Digit formula for E(x), plus the maximizing input it supplies."""
    power, r = 1, 0
    best, witness = 0, x
    while power <= x:
        if (x // power) % b:
            u = x % power
            excess = (b - 1) * r - 2 - u - digit_sum(b, u)
            if excess > best:
                best, witness = excess, x - u - 1
        power *= b
        r += 1
    return best, witness


def tables(b, h, e):
    n = b**h
    digits = [0] * n
    step = [e] * n
    excess = [0] * n
    peak = step[0]
    for x in range(1, n):
        digits[x] = digits[x // b] + x % b
        step[x] = x + digits[x] + e
        peak = max(peak, step[x])
        excess[x], witness = warp(b, x)
        require(0 <= witness <= x and step[witness] == peak == step[x] + excess[x],
                b, e, x, witness, excess[x], peak)

    color = [None] * n
    for x in reversed(range(1, n)):
        y = step[x]
        require(y > x, b, e, x, y)
        color[x] = y if y >= n else color[y]
    return step, excess, color


def locally_constant(color, x, H, m):
    """A separate color is allowed for each residue and each neighborhood."""
    by_residue = {}
    for point in range(x - H, x + H + 1):
        if by_residue.setdefault(point % m, color[point]) != color[point]:
            return False
    return True


def check_cuts(b, h, e, K, extra=0):
    D = b - 1
    m = D // (D & -D)
    H = K + m + extra
    require(K > 0 and H >= K + m)
    step, excess, color = tables(b, h, e)
    n = len(step)
    cuts = nontrivial = more_than_m = 0
    witness = None
    for x in range(H + 1, n):
        y = step[x]
        if y + H >= n or excess[x] > H or y - x < 2 * K + m:
            continue
        if not locally_constant(color, x, H, m) or not locally_constant(color, y, H, m):
            continue
        cuts += 1
        # Compute both sets literally. No first-crossing argument is
        # used in constructing the set on the right-hand side.
        prefix = set(color[1:y + 1])
        interior = set(color[x + K:y - K + 1])
        require(prefix == interior, b, e, x, y, sorted(prefix ^ interior))
        if excess[x] > 0 and len(prefix) >= 2:
            nontrivial += 1
            more_than_m += len(prefix) > m
            sample = (len(prefix), excess[x], x, y)
            if witness is None or sample > witness:
                witness = sample

    require(nontrivial > 0, b, e, K, H, "no multiple-color cut with positive warp")
    colors, E, x, y = witness
    print(f"b={b:2} n={n:5} e={e:2} m={m} K={K} H={H:2}: cuts={cuts}, "
          f"multi+warp={nontrivial}, >m+warp={more_than_m}, "
          f"example x={x} T(x)={y} E(x)={E} colors={colors}")
    return n - 1, cuts, nontrivial, more_than_m


if __name__ == "__main__":
    cases = ((2, 12, 40, 3), (3, 7, 20, 2), (4, 6, 0, 2),
             (7, 4, 40, 3), (8, 4, 20, 1), (10, 4, 80, 4), (13, 3, 40, 3, 1))
    results = [check_cuts(*case) for case in cases]
    tested, cuts, nontrivial, more_than_m = map(sum, zip(*results))
    require(more_than_m > 0, "no example above the residue count")
    print(f"Passed {tested} warp checks and {cuts} cut equalities, including "
          f"{nontrivial} with multiple colors and E(x)>0.")
