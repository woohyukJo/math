"""Finite two-drift examples for first entries at a repunit boundary.

All interpolation and orbit comparisons use integers. The schedule may
depend on the entry. Switching is allowed only before the first crossing;
after it the physical drift stays fixed. These examples do not establish
a meeting theorem for a single constant drift.
"""

from functools import lru_cache


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def digit_sum(b, x):
    result = 0
    while x:
        x, digit = divmod(x, b)
        result += digit
    return result


def cycle(m, target):
    require(0 <= target < m)
    phases = [target]
    while 2 * phases[-1] % m != target:
        phases.append(2 * phases[-1] % m)
    return phases


def times(P, A, p, u, residue, period):
    # Clearing denominators gives a closed interval of allowed times.
    num = 3 * (P + 2 * p - u)
    lo = (num + 3 * A + 2 * p - 1) // (3 * A + 2 * p)
    hi = num // (3 * A + p)
    first = lo + (residue - lo) % period
    require(1 <= first <= hi, P, A, p, u, lo, hi, residue)
    return range(first, hi + 1, period)


def steer(u, n, P, A, p, digits):
    """The target line has height u+i*(P+2*p-u)/n at step i."""
    rise = P + 2 * p - u
    require(n * (3 * A + p) <= 3 * rise <= n * (3 * A + 2 * p))
    x = u
    for i in range(n):
        require(0 <= x < P, "early exit", u, i, n)
        error = (x - u) * n - i * rise
        require(abs(error) <= n * p, "line error", u, i, n, error)
        x += digits[x] + A + (p if i+1 < n and error < 0 else 0)
    require(0 <= x - P <= 3 * p, "exit overshoot", u, n, x)
    return x - P


def replay(b, d, Y, P, p, u, n, offset):
    """Recompute the switching choices on the actual physical integers."""
    z = Y - P + u
    uses = 0
    for i in range(n):
        require(Y - P <= z < Y)
        error = (z - (Y - P + u)) * n - i * (P + 2 * p - u)
        require(abs(error) <= p * n)
        extra = p if i+1 < n and error < 0 else 0
        z += digit_sum(b, z) + d + extra
        uses += int(extra != 0)
    require(z == Y + offset, "physical crossing", b, u, z, offset)
    require(0 < uses < n, "both drift values required")


def example(b, K, length, target):
    P, D = b**K, b - 1
    m = D // (D & -D)
    p = 3 * D * K
    star = 3 * p + 1
    A, d = star - 1, star - length
    U = (b**length - 1) // D
    Y = U * P
    require(1 <= d < star and p % m == 0 and p >= 3 * D * K and A >= 3 * p)
    require(2 * A < P and d + digit_sum(b, U - 1) == A)
    require(d + digit_sum(b, U) == star)
    phases = cycle(m, target)
    period = len(phases)
    digits = bytearray(P)
    for z in range(1, P):
        digits[z] = digits[z // b] + z % b

    @lru_cache(maxsize=None)
    def suffix(z):
        # Direct iteration with the single local drift d_*.
        values = [z]
        while z < P:
            z += digits[z] + star
            values.append(z)
        return tuple(values)

    entries = [u for u in range(2 * A + 1) if (u + A) % m in phases]
    offsets, chosen, first_exits = set(), set(), set()
    attempts = 0
    for u in entries:
        phase = (u + A) % m
        require((Y - P + u + d) % m == phase)
        residue = -phases.index(phase) % period
        for attempt, n in enumerate(times(P, A, p, u, residue, period), 1):
            z = steer(u, n, P, A, p, digits)
            require((z + star) % m == (Y + z + d) % m == target)
            require(pow(2, n, m) * phase % m == target)
            last = suffix(z)[-1] - P
            if attempt == 1:
                first_exits.add(last)
            replay(b, d, Y, P, p, u, n, z)
            offsets.add(z)
            chosen.add(n)
            attempts = max(attempt, attempts)
            break
        else:
            raise AssertionError(("no selected time", b, K, u))

    # The local offsets determine the rest of the physical path exactly.
    common = None
    for z in sorted(offsets):
        route = suffix(z)
        point = Y + z
        for v in route[1:]:
            require(point < Y + P)
            point += digit_sum(b, point) + d
            require(point == Y + v)
        require(point >= Y + P)
        common = set(route) if common is None else common.intersection(route)
    require(len(offsets) > 1 and common, b, K, "no shared visit")
    meeting = min(common)
    visit_times = {suffix(z).index(meeting) for z in offsets}
    exit_times = {len(suffix(z)) - 1 for z in offsets}
    exits = {suffix(z)[-1] - P for z in offsets}
    require(len(exits) == 1, b, K, exits)
    require(attempts == 1 and first_exits == exits)
    print(f"b={b} K={K} P={P} d={d} p={p} d*={star} U={U} "
          f"phase={target} period={period} entries={len(entries)} offsets={sorted(offsets)} "
          f"n={min(chosen)}..{max(chosen)} max_tries={attempts} "
          f"first_choice_exits={sorted(first_exits)} common_point={Y+meeting} "
          f"suffix_times={sorted(visit_times)} exit_offset={min(exits)} "
          f"exit_times={sorted(exit_times)}")
    return len(entries), len(visit_times) > 1


if __name__ == "__main__":
    # Illustrations of the controller, with direct continuation in
    # place of the asymptotic PowerDrift step.
    cases = ((7, 6, 1, 2), (10, 6, 2, 1))
    results = [example(*args) for args in cases]
    print(f"Passed {len(cases)} finite cases, {sum(n for n, _ in results)} entries.")
