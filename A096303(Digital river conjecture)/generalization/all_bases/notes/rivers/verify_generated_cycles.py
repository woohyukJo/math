"""Generate the certificates in GeneratedCycles directly from the radices."""
import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import gcd
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_entrance_chain import chain, direct, full_part, requirements
from verify_matched_rows import batch
from verify_orbit_windows import reverse_ratio
from verify_radix_band import weight
from verify_short_carry import UNIT, build, cycles, parameters, reverse_gap


@dataclass(frozen=True)
class Passage:
    price: int
    code: int
    lift: int

    def covers(self, value):
        return self.code > 0 and self.price <= value <= self.price + self.lift


def inventory(lo, hi):
    table = {}
    for b in range(lo, hi+1):
        D = b-1
        step = D & -D
        m = D//step
        remaining = set(range(1, m))
        while remaining:
            x = y = min(remaining)
            n = 0
            while y in remaining:
                remaining.remove(y)
                n += 1
                y = 2*y % m
            assert y == x and n > 1
            count = full_part(n, b)
            assert count == gcd(n, b**4)
            table[b, step*x] = (n, count)
        assert {x: n for (base, x), (n, _) in table.items() if base == b} == dict(cycles(b))
    if (lo, hi) == (11, 127):
        assert len(table) == 400
        assert tuple(map(sum, zip(*table.values()))) == (5186, 1278)
    return table


def graph(exe, table, jobs, requests):
    # v=1 is the reverse bound. v=0 or 2+i is the forward bound.
    requests = sorted(requests, key=lambda t: -t[0]**t[3]*table[t[:2]][0])
    tasks = [q + parameters(q[0], q[3])[-2:] for q in requests]
    output = {}
    for inp, row in zip(tasks, batch(exe, tasks, jobs), strict=True):
        b, x, code, k, width, cap = inp
        assert len(row) == 7 and row[:5] == (b, x, table[b, x][0], code, k)
        assert 0 < row[5] <= cap and row[6] > 0
        assert inp[:4] not in output
        output[inp[:4]] = row[5]
    return output


def ordered(exe, table, jobs):
    keys = [key for key in table if key[0] > 22]
    result = {}
    for key, row in zip(keys, batch(exe, keys, jobs, "details"), strict=True):
        assert len(row) == 6 and row[:3] == key + (table[key][0],)
        g, p, h = row[3:]
        assert 1 <= g <= key[0] and 0 <= p <= key[0]//2 and 0 <= h <= 9
        result[key] = (g, p, h)
    return result


def reverse_data(exe, table, jobs):
    keys = [(b, x, 1, 3 if b < 44 else 2) for b, x in table]
    values = graph(exe, table, jobs, keys)
    return {(b, x): (k, values[b, x, code, k]) for b, x, code, k in keys}


def cutoffs(b, k, value):
    if b < 22:
        assert k == 3 and 7*(b-1)+1+Q(b, 4) < Q(b**4, 40)
        for a in range(-1, 3):
            try:
                reverse_gap(b, a, value)
            except AssertionError:
                continue
            return a, 3, 3
        return 3, 3, 3
    assert 6*(b-1)+1+Q(b, 4) < (Q(1, 40) if b < 32 else Q(1, 100))*b**3
    r = Q(b-1, b)
    def first(e):
        left = reverse_ratio(b, k, e)*value
        return next((a for a in range(-(b//4), 3) if left > UNIT*r**a), 3)
    return tuple(first(e) for e in (1, 2, 3))


def passages(exe, table, jobs, reverse):
    tasks = []
    for (b, x), (n, G) in table.items():
        limits = cutoffs(b, *reverse[b, x])
        tasks.extend((b, x, n, i, *limits) for i in range(G))
    tasks.sort(key=lambda t: -t[0]**3*(t[2]//gcd(t[2], t[0]**3)))
    answers = {}
    counts = [0, 0, 0, 0]
    for q, row in zip(tasks, batch(exe, tasks, jobs, "generate"), strict=True):
        assert row[:4] == q[:4] and len(row) == 10 and q[:4] not in answers
        b, x, n, i = q[:4]
        seed, a, tag, gain, proof, work = row[4:]
        if tag:
            h, rest = divmod(tag, 100)
            e, j = divmod(rest, 10)
            assert 4 <= h <= 16 and 1 <= e <= 3 and 1 <= j <= 2
            assert -(b//4) <= a <= 2 and a >= q[3+e] and 0 <= gain < b-1
            assert proof == n//gcd(n, b**3)+3*(n//gcd(n, b**4))
            assert proof <= work
            if b < 22:
                assert a >= -1 and tag == 411
                assert reverse_gap(b, a, reverse[b, x][1]) >= 0
        else:
            assert a == 3 and proof == gain == 0
        answers[q[:4]] = Passage(a, tag, gain)
        counts[0] += proof
        counts[1] += work
        counts[2] += proof*b**3
        counts[3] += work*b**3
    print("Signed bounds, proof cells, all cells, proof inputs, all inputs",
          sum(bool(w.code) for w in answers.values()), *counts, flush=True)
    return answers


def floor_tests(exe, jobs, words):
    # Begin with the coefficient just below each proposed passage.
    price = {key: min(2, w.price) for key, w in words.items()}
    totals = visits = 0
    pending = list(price)
    for _ in range(2):
        pending.sort(key=lambda t: -t[0]**4*t[2]//gcd(t[2], t[0]**4))
        inputs = [q + (price[q]-1,) for q in pending]
        pending = []
        for q, row in zip(inputs, batch(exe, inputs, jobs, "try"), strict=True):
            assert len(row) == 8 and row[:5] == q
            assert -2*(q[0]-1) <= row[5] < q[4] and row[-1] > 0
            totals += row[-1]
            visits += row[-1]*q[0]**2
            if row[6] == -1:
                pending.append(q[:4])
                price[q[:4]] -= 1
            else:
                assert 0 <= row[6] <= q[0] and q[4]+1 == price[q[:4]]
    assert not pending, pending
    print("Certified group floors, cells, inputs including proposals",
          len(price), totals, visits, flush=True)
    return price

def loss_tests(exe, table, jobs, floors, words, prices):
    tests = []
    for (b, x), (n, G) in table.items():
        keys = [(b, x, n, i) for i in range(G)]
        if b < 43 or any(words[q].covers(floors[q]) for q in keys):
            continue
        C = max(words[q].price for q in keys)
        if all(floors[q] == C-1 and words[q].covers(C) for q in keys):
            tests.extend(q + (C-1,) for q in keys)

    tests.sort(key=lambda t: -t[0]**3*t[2])
    certified = set()
    shifted = blocks = 0
    for q, row in zip(tests, batch(exe, tests, jobs), strict=True):
        assert len(row) == 14 and row[:5] == q and row[5] in (0, 1)
        if not row[5]:
            continue
        b, x, n, i, a = q
        assert -2*(b-1) <= row[6] < a and row[7] > 0 and 0 <= row[-1] <= 8
        assert 43 <= b <= 127 and b**4 % table[b, x][1] == 0
        assert 17*(b-1) < b*b and 8*(b-1)*b**4 < b**6//2
        g, p, h = prices[b, x]
        assert 1 <= h <= 5 and 1 <= p <= b//2
        r = Q(b-1, b)
        L = (1-r**b)/(1-r)
        err = Q(h+3, b)+Q(4*(h+4), b**2)
        assert 1/L**2+r**(p-a)*(1+r/L) < 1-err
        shifted += int(row[-1] > 0)
        blocks += row[-2]
        certified.add(q[:4])
    print("Single-phase losses, using further shifts, shifted cells",
          len(certified), shifted, blocks, flush=True)
    return certified


def classify(table, floors, words, losses):
    data = {}
    centers = []
    for (b, x), (n, G) in table.items():
        keys = [(b, x, n, i) for i in range(G)]
        lower = [floors[q] for q in keys]
        exact = [words[q].covers(floors[q]) for q in keys]
        widths = [3 if q in losses else 1 for q in keys]
        if b < 22 or (not any(exact) and max(widths) == 1):
            C = max(lower)
            assert G == gcd(n, b**3)
            for i, q in enumerate(keys):
                for a in sorted({C, lower[i]}):
                    if not words[q].covers(a):
                        centers.append(q + (a, int(a != lower[i])))
                exact[i] = True
        else:
            C = max(words[q].price for q in keys)
            assert all(words[q].covers(C) for q in keys)
        assert C <= 2 and max(lower) <= C
        if 3 in widths:
            assert min(lower) == C-1 and all(w == 1 or d == C-1
                                             for w, d in zip(widths, lower))
        assert any(t or w == 3 for t, w in zip(exact, widths))
        data[b, x] = C, lower, exact, widths
    return data, centers


def check_centers(exes, jobs, tests, reverse):
    tasks = set()
    for b, x, n, i, a, zero in tests:
        tasks.add((b, x, n, 4, 0, a, 14, 1, 1))
        k, value = reverse[b, x]
        if b < 22:
            assert k == 3 and reverse_gap(b, a, value, b) >= 0
        else:
            assert b >= 49 and k == 2
            assert 7*(b-1)+1+Q(b, 4) < Q(b**4, 100)
            assert reverse_ratio(b, k, 1)*value > UNIT*Q(b-1, b)**a

    tests.sort(key=lambda t: -t[0]**3*t[2])
    for q, row in zip(tests, batch(exes["center"], tests, jobs), strict=True):
        assert len(row) == 9 and row[:6] == q
        assert row[6] == 14*(q[2]//gcd(q[2], q[0]**3)) and row[-1] > 0
    jobs0 = sorted(tasks, reverse=True)
    for q, row in zip(jobs0, batch(exes["word"], jobs0, jobs), strict=True):
        assert row[:9] == q and row[9:] == (gcd(q[2], q[0]**4), 1)
    print("Centered tests and high recoveries", len(tests), len(tasks), flush=True)


@cache
def supports_gap(b, p):
    if p < 3:
        return False
    r = weight(b, p)
    return (0 < r < 1 and (1-r**b)*r**p <= 1-r
            and r**(-3)+r**b < 1+r**3)


def sufficient(b, x, data, g):
    C, lower, exact, widths = data
    if g < C+3 or (3 in widths and not supports_gap(b, g-C)):
        return False
    _, checks = requirements(b, x, C, lower, exact, [g]*len(lower), widths)
    return all(direct(*test) for test in checks)


def speed_bounds(exe, jobs, table, data, prices):
    tasks = []
    for (b, x), (n, G) in table.items():
        if b <= 22:
            if b % n == 0:
                assert G == n
                tasks.extend((b, x, 2+i, 4) for i in range(n))
            else:
                tasks.append((b, x, 0, 4))
        elif not sufficient(b, x, data[b, x], prices[b, x][0]):
            tasks.append((b, x, 0, 3))

    additional = {}
    for (b, x, mode, k), value in graph(exe, table, jobs, tasks).items():
        r, length, err = parameters(b, k)[:3]
        additional[b, x, mode] = max(
            g for g in range(1, b+1)
            if (1-err)*value*r**(g-1) > UNIT*length**(k-1))
    results = {}
    for (b, x), (C, low, exact, widths) in data.items():
        candidates = prices.get((b, x), (1, 0, 0))
        g = max(candidates[0], additional.get((b, x, 0), 1))
        speeds = [max(g, additional.get((b, x, 2+i), 1)) for i in range(len(low))]
        if 3 in widths:
            assert supports_gap(b, min(speeds)-C)
        results[b, x] = (C, low, exact, speeds, widths)
    print("Additional speed graphs", len(tasks), flush=True)
    return results


def time_bounds(data):
    counts, orders = Counter(), Counter()
    for (b, x), row in data.items():
        J, level = chain(b, x, *row)
        counts[J] += 1
        orders[level] += 1
    print("First blocks", sorted(counts.items()), flush=True)
    print("Mass mesh orders (1 for scalar)", sorted(orders.items()), flush=True)


def generate(lo, hi, jobs):
    assert 11 <= lo <= hi <= 127 and jobs > 0
    table = inventory(lo, hi)
    print("Range, cycles, groups", lo, hi, len(table),
          sum(x[1] for x in table.values()), flush=True)
    if not table:
        return {}

    sources = dict(graph="block_potentials.c", order="verify_ordered_charge.c",
                   word="../rivers/orbit_words.c", upper="../rivers/group_floors.c",
                   loss="../rivers/single_phase.c", center="../rivers/centered_cells.c")
    with TemporaryDirectory() as tmp:
        exes = {}
        for key, src in sources.items():
            exes[key] = Path(tmp)/(key + (".exe" if os.name == "nt" else ""))
            build(exes[key], src)
        prices = ordered(exes["order"], table, jobs)
        reverse = reverse_data(exes["graph"], table, jobs)
        words = passages(exes["word"], table, jobs, reverse)
        floors = floor_tests(exes["upper"], jobs, words)
        losses = loss_tests(exes["loss"], table, jobs, floors, words, prices)
        data, tests = classify(table, floors, words, losses)
        check_centers(exes, jobs, tests, reverse)
        return speed_bounds(exes["graph"], jobs, table, data, prices)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=min(12, os.cpu_count() or 1))
    cli.add_argument("--lo", type=int, default=11)
    cli.add_argument("--hi", type=int, default=127)
    args = cli.parse_args()
    jobs = args.jobs
    if jobs < 1 or not 11 <= args.lo <= args.hi <= 127:
        cli.error("Use a positive worker count and a range in 11 through 127.")
    data = generate(args.lo, args.hi, jobs)
    time_bounds(data)
    print("All generated cycles in the requested range passed.", flush=True)


if __name__ == "__main__":
    main()
