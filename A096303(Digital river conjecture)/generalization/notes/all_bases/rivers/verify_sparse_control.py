"""Finite integer examples of sparse control on signed rows.

Successful models use N=b**(r+u). The thresholds are illustrative.
The last section reports small examples where a variant leaves the
signed chart. An exit is detected from actual values, without clipping.
This is not a test of an asymptotic cutoff or of unrestricted meeting.
"""

from collections import Counter
from typing import NamedTuple


def require(test, *context):
    if not test:
        raise AssertionError(context)


def digits(b, x):
    require(x >= 0, b, x)
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def cycle(m, phase):
    out = [phase]
    while 2 * out[-1] % m != phase:
        out.append(2 * out[-1] % m)
    return out


class Result(NamedTuple):
    status: str
    time: int
    clock: int
    y: int
    phase: int
    pulses: int
    peak: int
    plain_y: int


def run(b, r, u, threshold, start, j, extension=0):
    D = b - 1
    m = D // (D & -D)
    P, N, a = b**r, b**(r + u + extension), D * u
    A = P - D * r - a
    require(A > 0 and 0 <= start < 2 * P)
    phase = (start + A) % m
    require(2 <= j <= len(cycle(m, phase)) + 1)

    def lower(z):
        return z + digits(b, z) + A

    # Until the first hit the controlled orbit agrees with T_A.
    X, t = start, 0
    while (t + 2) * P - 1 - X < j * P:
        if t + 2 - j >= N:
            i = t + 2 - j
            y = X - i * P
            return Result("no hit", t, i, y, (X + A) % m, 0, abs(y), y)
        X, t = lower(X), t + 1
    i = t + 2 - j
    y = X - i * P
    require(1 <= i <= N and y < 0, b, r, start, t)
    pulses, peak, plain = 0, abs(y), X
    while i < N and abs(y) < P:
        # Compute both the predicted coordinate and the independent
        # physical update. Only the latter is used for the next state.
        clock_cost = digits(b, i - 1)
        if y < 0:
            raw = y + clock_cost - a - digits(b, -1 - y)
        else:
            raw = y + digits(b, y) + digits(b, i) - D * r - a
        physical = lower(X)
        require(physical == (i + 1) * P + raw, b, start, j, i, y, raw)
        pulse = 0
        if y < 0 and clock_cost <= threshold and raw < 0:
            pulse = m * ((-raw + m - 1) // m)
            require(pulse > 0 and pulse % m == 0)
            require(raw + pulse - m < 0 <= raw + pulse < m)
            pulses += 1
        X, plain = physical + pulse, lower(plain)
        i, t = i + 1, t + 1
        y = X - i * P
        peak = max(peak, abs(y))
        require(y == raw + pulse and i == t + 2 - j)
        require((X + A) % m == (plain + A) % m)

    out = (X + A) % m
    require(out == pow(2, t, m) * phase % m, b, start, t, "phase")
    status = "complete"
    if peak >= P:
        status = "upper exit" if y >= P else "lower exit"
    elif y < 0:
        status = "negative end"
    if status == "complete":
        require(t == N + j - 2 and i == N and 0 <= y < P)
        require((y + 2) % m == out)
    return Result(status, t, i, y, out, pulses, peak, plain - i * P)


def example(b, r, u):
    D = b - 1
    m = D // (D & -D)
    P, N, threshold = b**r, b**(r + u), D * u
    A = P - D * r - threshold
    entries = sorted(set(range(m)) | {P // 2, P - 1, P, 2 * P - 1})
    slots = sum(digits(b, k) <= threshold for k in range(N - 1))
    counts = Counter()
    costs, peak, raw_outside = [], 0, 0
    witness = None
    zero_case = None
    for x in entries:
        phases = cycle(m, (x + A) % m)
        options = {}
        for j in range(2, len(phases) + 2):
            result = run(b, r, u, threshold, x, j)
            require(result.status == "complete", b, r, u, x, j, result)
            require(result.pulses <= slots)
            if x == 0 and j == 2:
                zero_case = (result.plain_y, result.y)
            costs.append(result.pulses)
            peak = max(peak, result.peak)
            raw_outside += not (0 <= result.plain_y < P)
            options[result.phase] = j
            counts["routes"] += 1
            counts["steps"] += result.time
            counts["pulses"] += result.pulses
            if result.y != result.plain_y:
                counts["different endpoints"] += 1
        require(set(options) == set(phases), b, x, options, phases)
        counts["starts"] += 1
        if witness is None or len(options) > len(witness[1]):
            witness = x, options
    require(peak < P)
    print(f"b={b} r={r} u={u} A={A} P={P} N={N} threshold={threshold} "
          f"starts={counts['starts']} routes={counts['routes']} max_abs={peak} "
          f"pulses={min(costs)}..{max(costs)} eligible_clocks={slots} "
          f"plain_outside={raw_outside} y_plain_controlled_0_2={zero_case} start={witness[0]} phase_to_j={witness[1]}")
    return counts


def limitation(b, r, u, threshold, extension):
    result = run(b, r, u, threshold, 0, 2, extension)
    require(result.status in ("upper exit", "lower exit"), b, result)
    print(f"Small-model limitation: b={b} r={r} u={u} threshold={threshold} "
          f"P={b**r} N={b**(r+u+extension)} start=0 j=2: {result.status} "
          f"at clock={result.clock}, y={result.y}, pulses={result.pulses}")


if __name__ == "__main__":
    total = Counter()
    for case in ((2, 9, 2), (3, 5, 1), (4, 3, 1), (5, 3, 1),
                 (6, 3, 1), (7, 3, 1), (8, 3, 1)):
        total.update(example(*case))
    print("Completed examples:", dict(total), "plain pulses=0")
    # A lower threshold, then a longer horizon with the original threshold.
    # Neither run is included in the preceding counts.
    limitation(4, 3, 1, 2, 0)
    limitation(4, 3, 1, 3, 2)
