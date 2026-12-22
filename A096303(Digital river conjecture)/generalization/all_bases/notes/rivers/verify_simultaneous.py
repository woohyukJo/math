"""Finite orbit examples for SimultaneousIntervals, Sections 5 and 6.

Each example uses one constant drift throughout all sets. Enumerate the
actual error lists, and test the same positions again inside a translated
block at external drift one. No asymptotic threshold is tested here.
"""


def require(cond, *info):
    if not cond:
        raise AssertionError(info)


def digit_sum(x, b):
    require(x >= 0, x)
    total = 0
    while x:
        x, r = divmod(x, b)
        total += r
    return total


def errors(steps, budget):
    if not steps:
        yield ()
    else:
        for h in range(-budget, budget + 1):
            for tail in errors(steps - 1, budget - abs(h)):
                yield (h,) + tail


def example(b, d):
    m = (b - 1) // ((b - 1) & -(b - 1))
    n, t, budget = 15, 5, 2
    external = 1
    scale = b**10
    prefix = (b**(d - external) - 1) // (b - 1)
    Y = prefix * scale
    require(digit_sum(Y, b) + external == d, b, d)
    total, lag_tests = 0, 0
    palettes = []
    for center in (10, b**3 + 5):
        palette = {}
        trajectories = {}
        for v in range(center, center + 3):
            for noise in errors(t, budget):
                x = v
                residue = pow(2, t, m) * (x + d)
                residue += sum((1 << (t - i)) * u
                               for i, u in enumerate(noise, 1))
                residue %= m
                trace = [x]
                for i in range(n):
                    x += digit_sum(x, b) + d
                    if i < t:
                        x += noise[i]
                    require(0 <= x < scale, b, x)
                    trace.append(x)
                require((trace[t] + d) % m == residue, b, v, noise)
                require(palette.setdefault(residue, x) == x, b, d, v, noise)
                total += 1
                if not any(noise):
                    trajectories[v] = trace

        require(len(set(palette.values())) == len(palette), b, d, palette)
        palettes.append(len(palette))
        for trace in trajectories.values():
            for i in range(1, t + 1):
                for u in range(-budget, budget + 1):
                    a = Y + trace[i] + u
                    phase = pow(2, t - i, m) * (a + external) % m
                    for _ in range(n - i):
                        a += digit_sum(a, b) + external
                    require(a == Y + palette[phase], b, d, i, u)
                    lag_tests += 1
    print(f"base={b} drift={d} phase counts={palettes} "
          f"error lists with starts={total} translated inputs={lag_tests}")
    return total, lag_tests


if __name__ == "__main__":
    cases = [(5, 18), (6, 27), (7, 38), (8, 52), (9, 68), (10, 86),
             (12, 126), (13, 149), (15, 95), (17, 125)]
    outcomes = [example(*case) for case in cases]
    print("Passed", sum(x for x, _ in outcomes), "paths and",
          sum(y for _, y in outcomes), "translated inputs.")
