"""FiniteEntrance. One last-hold recursion and one mass test, bases 11..256."""
import argparse
from bisect import bisect_left
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import verify_generated_cycles as direct
from verify_radix_band import cycles as phase_lists
from verify_short_carry import DEPTH, Grid, build, cycles
from verify_suffix_entrance import batch, lines


@dataclass(frozen=True)
class Row:
    # Prices and group bounds are at the original integer scale.
    b: int
    x: int
    period: int
    C: int
    floor: tuple
    speed: tuple
    width: tuple
    second: tuple
    later: tuple
    unit_cap: int | None = None


def surviving(row):
    """Column j records all witnesses consistent with blocks j,...,2."""
    cap = row.second
    for j in range(2, row.b+1):
        if not any(cap):
            return
        yield j, cap
        nxt = cap[1:]+cap[:1]
        cap = tuple(tuple(a for a in tags if after and a <= after[-1]+1)
                    for tags, after in zip(row.later, nxt, strict=True))
    raise AssertionError(("nonempty terminal column", row.b, row.x))


@cache
def price(b, p):
    """Largest numerator on a fixed grid. Check admissibility separately."""
    assert p >= 1
    lo, den = 0, 10**7
    hi = den
    while lo+1 < hi:
        x = (lo+hi)//2
        if (den**b-x**b)*x**p <= (den-x)*den**(b+p-1):
            lo = x
        else:
            hi = x
    return Q(lo, den)


@cache
def scalar(b, p, h, u, v, w):
    # p = F - top, h = top - d, u = A - d.
    assert 0 <= h <= u < b and 1 <= v < b and 0 <= w and h+w < b
    assert p >= 3 and 2*p <= b*b//2-(b+2)//3
    r = price(b, p)
    L = (1-r**b)/(1-r)
    assert 0 < r < 1 and L*r**p <= 1
    return L*r**h >= 1 and r**(-u)*(1-r**v)+r**(b-h) < r**w


def compress(grids, v, w, depth):
    """Find larger certified intervals by searching back from the target."""
    b = grids[0].b
    top = b**DEPTH
    scale, total = b**(DEPTH-depth), v*b**(depth-1)
    x = w*(top//b)
    trail = []
    for g in grids:
        L = [g.factor.numerator*g.mass(i*scale) for i in range(total+1)]
        trail.append((g, g.factor.denominator, L, [], []))

    # For each weight keep the first index of each new record.
    for i in range(total):
        for g, den, L, peaks, locations in trail:
            value = L[i]-den*g.mass(x)
            if not peaks or value > peaks[-1]:
                peaks.append(value)
                locations.append(i)
        x = min(g.upper(x, i) for g in grids)
        if x >= top:
            return []

    # At an earlier cut allow the largest height consistent with the
    # chosen final bound. No minimality claim is needed.
    t, y = total, top-1
    trace = []
    while t:
        options = []
        for k, (g, den, L, peaks, locations) in enumerate(trail):
            goal = L[t]-den*g.mass(y)
            j = bisect_left(peaks, goal)
            if j == len(peaks) or (i := locations[j]) >= t:
                continue
            lo, hi = 0, top
            while lo+1 < hi:
                mid = (lo+hi)//2
                if L[i]-den*g.mass(mid) >= goal:
                    lo = mid
                else:
                    hi = mid
            options.append((i, -lo, k))
        i, neg, k = min(options)
        trace.append((t*scale, y, k))
        t, y = i, -neg
    trace.reverse()
    return trace


def intervals(b, p, u, v, w, weights, trace):
    """Check only the selected rational comparisons, with no search."""
    top = b**DEPTH
    j, x = 0, w*(top//b)
    for i, y, k in trace:
        assert 0 <= k < len(weights)
        r = weights[k]
        assert 0 < r < 1 and 0 <= j < i <= v*(top//b)
        assert x <= y < top
        g = Grid(b, r, p, u, 1)
        assert g.mass(y)-g.mass(x) >= g.factor*(g.mass(i)-g.mass(j))
        j, x = i, y
    assert j == v*(top//b)


@cache
def timing(b, p, h, u, v, w):
    if scalar(b, p, h, u, v, w):
        return 1, 1
    assert h == 0
    for depth in (3, 4):
        trial = (price(b, p), Q(".4"), Q(".75"), Q(".82"), Q(".85"),
                 Q(".90"), Q(".948"), Q(".97"))
        weights = [z for z in trial if (1-z**b)/(1-z)*z**(b*b//2-(b+2)//3-p) < 1]
        path = compress([Grid(b, z, p, u, depth) for z in weights], v, w, depth)
        if path:
            intervals(b, p, u, v, w, weights, path)
            return depth, len(path)
    raise AssertionError((b, p, h, u, v, w))


def normalized(row, j, i, tokens, last):
    """The same integer tuple is used for every mass test."""
    cap = row.unit_cap
    floors = row.floor
    d, post = floors[i], floors[(i+1) % len(floors)]
    speed = row.speed[i]
    w = row.width[i]
    if cap is None:
        cap = d
    elif j <= 2:
        d = post = min(floors)
    else:
        speed = max(speed, tokens[0])
        if j == last:
            w = 0
    A = row.C+j
    v = A-post if j else A+2-d
    return row.b, speed-cap, cap-d, A-d, v, w if j else 1


def check(row):
    b, x, C = row.b, row.x, row.C
    G = direct.full_part(row.period, b)
    assert G > 0 and all(len(v) == G for v in
                         (row.floor, row.speed, row.width, row.second, row.later))
    d = min(row.floor)
    assert 4*d >= -b and max(row.floor) <= C <= (b+2)//3
    assert min(row.speed) >= C+3 and b+d-2 >= min(b-2, (b+1)//2+8)
    for data in (row.second, row.later):
        assert all(list(ts) == sorted(set(ts)) and all(0 < a <= b for a in ts)
                   for ts in data)
    trace = list(surviving(row))
    J = 2+len(trace)
    assert J+C-d+2 <= b
    if row.unit_cap is not None:
        N = J-2
        low, top = min(row.speed), row.unit_cap
        gap = C-d
        assert 1 <= N <= G and d <= top <= C and low >= C+6
        assert low-d > 2*gap+4 and 2*gap+N+5 <= b
        assert 1000*(gap+N+1) < 139*b
        assert scalar(b, low-C, gap, gap+2, gap+2, 2)
    universal = tuple((b,) for _ in range(G))
    obligations = [(j, i, normalized(row, j, i, ts, J-1))
                   for j, col in [(0, universal), (1, universal), *trace]
                   for i, ts in enumerate(col) if ts]
    each = [timing(*args) for _, _, args in obligations]
    return J, obligations, each


def exact_rows(data):
    for (b, x), (C, lower, exact, speeds, widths) in data.items():
        ell = dict(cycles(b))[x]
        G = direct.full_part(ell, b)
        assert G == len(lower) == len(exact) == len(speeds) == len(widths)
        assert all(w in (1, 3) and (w != 3 or d == C-1)
                   for d, w in zip(lower, widths, strict=True))
        if 3 in widths:
            assert direct.supports_gap(b, min(speeds)-C)
        fast = min(b-2, (b+1)//2+8)
        spare = tuple(int(ok and a == C-1) for ok, a in zip(exact, lower, strict=True))

        def post(i, j):
            L = min(b-1, b+C+j-1-fast)
            if j == 2 and not spare[(i+2) % G]:
                L = min(L, 1+spare[(i+1) % G])
            assert L >= 1
            mark = exact[i] or widths[i] == 3
            if j >= 3:
                # Whenever the size test in check() holds, all marks
                # are usable after block two, up to and including J.
                assert j+C-lower[i] <= L
            return () if mark and j+C-lower[i] <= L else (b,)

        second = tuple(post((i+1) % G, 2) for i in range(G))
        later = tuple(post((i+1) % G, 3) for i in range(G))
        yield Row(b, x, ell, C, tuple(lower), tuple(speeds), tuple(widths), second, later)


def fast_row(b, x, ell, low, top, C, g, tags):
    """Generate just the floor proposals. check() repeats all implications."""
    G = direct.full_part(ell, b)
    G0 = gcd(ell, b**4)
    assert G % G0 == 0 and len(tags) == G
    assert low <= top <= C and all(g <= a <= b//2+2 for s in tags for a in s)
    before = tags[-1:]+tags[:-1]

    def assemble(floors):
        return Row(b, x, ell, C, tuple(floors)*(G//G0), (g,)*G, (2,)*G,
                   ((b,),)*G, before, top)

    d = low
    while not scalar(b, g-C, C-d, C+2-d, C+2-d, 2):
        d += 1
        assert d <= min(1, top)
    lifts = [d]*G0
    trace = list(surviving(assemble(lifts)))
    for j, live in reversed(trace[1:]):
        for i, ts in enumerate(live):
            if not ts:
                continue
            while not scalar(*normalized(assemble(lifts), j, i, ts, len(trace)+1)):
                a, v = i % G0, (i+1) % G0
                k = a if lifts[a] <= lifts[v] else v
                lifts[k] += 1
                assert lifts[k] <= min(1, top)
    tasks = [(b, x, ell, i, a-1) for i, a in enumerate(lifts) if a > low]
    return assemble(lifts), tasks

def upper_data(folder, jobs):
    files = {"charge": "verify_ordered_charge.c", "unit": "verify_digit_witness.c",
             "sets": "../rivers/verify_radix_band.c", "floor": "../rivers/group_floors.c"}
    exes = {}
    for key, name in files.items():
        exes[key] = folder/(key+(".exe" if os.name == "nt" else ""))
        build(exes[key], name)
    with ThreadPoolExecutor(min(2, jobs)) as pool:
        ordered, unit = tuple(pool.map(lambda t: subprocess.check_output([exes[t]]),
                                       ("charge", "unit")))
    return fast_rows(ordered, unit, exes["sets"], exes["floor"])


def fast_rows(ordered, unit, inverse, upper):
    # The two initial comparison words and the upper bound for speed b.
    fast, bounds = {}, {}
    for b, x, ell, base, g, *_ in lines(ordered):
        if b >= 128:
            assert (b, x) not in fast and g >= base
            fast[b, x] = ell, max(6, g)
    for b, x, ell, low, top, C, first in lines(unit):
        assert (b, x) not in bounds and first <= low <= top <= C
        bounds[b, x] = ell, low, top, C

    queries, data = [], []
    for b in range(128, 257):
        for cycle in phase_lists(b):
            x, ell = cycle[0], len(cycle)
            k, g = fast.pop((b, x))
            h, low, top, C = bounds.pop((b, x))
            assert k == h == ell
            assert 5*(max(t for t in cycle if 2*t < b-1)+3-low) <= 3*b
            queries.append((b, x, ell, direct.full_part(ell, b), g))
            data.append((low, top, C))
    assert len(data) == 742 and not fast and not bounds
    raw = "".join(" ".join(map(str, q))+"\n" for q in queries)
    answers = lines(subprocess.check_output([inverse, "sets"], input=raw.encode("ascii")))
    rows, tests = [], []
    for query, coeff, answer in zip(queries, data, answers, strict=True):
        b, x, ell, G, g = query
        assert answer[:4] == query[:4] and answer[4] == 80*b < b*b
        low, top, C = coeff
        tags = []
        tail = iter(answer[5:])
        for _ in range(G):
            count = next(tail)
            assert 0 <= count <= b
            tags.append(tuple(next(tail) for _ in range(count)))
        assert not list(tail)
        row, needed = fast_row(b, x, ell, low, top, C, g, tuple(tags))
        rows.append(row)
        tests.extend(needed)
    assert len(tests) == len(set(tests))
    cells = 0
    for q, result in zip(tests, batch(upper, tests), strict=True):
        assert len(result) == 8 and result[:5] == q
        ref, peak, count = result[5:]
        assert -2*(q[0]-1) <= ref < q[-1] and 0 <= peak <= q[0] and count > 0
        cells += count
    print("Additional group floors, tested cells", len(tests), cells, flush=True)
    return rows


def verify(rows):
    expected = {(b, x): ell for b in range(11, 257) for x, ell in cycles(b)}
    assert len(expected) == 1142
    blocks, order = Counter(), Counter()
    groups = lengths = late = 0
    unique = {}
    for row in rows:
        assert expected.pop((row.b, row.x)) == row.period
        J, terms, sizes = check(row)
        groups += len(row.floor)
        blocks[J] += 1
        order[max(sizes)[0]] += 1
        lengths += len(terms)
        late += sum(j >= 3 for j, _, _ in terms)
        for (_, _, req), size in zip(terms, sizes, strict=True):
            assert unique.setdefault(req, size) == size
    assert not expected and groups == 3896
    print("Cycles, rotation groups, time tests, from block 3", len(rows), groups, lengths, late)
    print("First empty column", sorted(blocks.items()))
    print("Mass orders by cycle", sorted(order.items()))
    print("Distinct time tests", len(unique), "by order", sorted(Counter(t[0] for t in unique.values()).items()))
    print("Intervals for nonscalar tests", sum(n for k, n in unique.values() if k > 1))
    print("All entries passed without a circular extension.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=min(10, os.cpu_count() or 1))
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("Use a positive worker count.")
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(2) as pool:
        if args.jobs >= 3:
            later = pool.submit(upper_data, Path(tmp), 2)
            rows = list(exact_rows(direct.generate(11, 127, args.jobs-2)))
            rows.extend(later.result())
        else:
            rows = list(exact_rows(direct.generate(11, 127, args.jobs)))
            rows.extend(upper_data(Path(tmp), args.jobs))
    verify(rows)


if __name__ == "__main__":
    main()
