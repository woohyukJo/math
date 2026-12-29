"""Finite hypotheses in CenteredCells, checked using integer arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd
import argparse
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_neighbor_floors import exclusion
from verify_orbit_windows import execute, reverse_ratio, weight
from verify_short_carry import UNIT, build, cycles, parameters, reverse_gap

# b, d0, c_i in group order, groups using centered cells at c_i,
# speed lower bound, ordered potential (p, m) or a forward graph of size b^4.
CASES = (
    (12, 1, (1, 2), (0,), 7, None),
    (14, 1, (1, 1, 2, 2), (0, 1), 8, None),
    (16, 1, (1, 0, 1, 0), (), 5, None),
    (16, 7, (1, 1, 1, 1), (1,), 6, None),
    (18, 1, (2, 2, 1, 2, 2, 2, 1, 2), (6,), 9, None),
    (19, 2, (1,), (0,), 9, None),
    (49, 16, (-3,), (0,), 10, (14, 1)),
    (52, 17, (-3, -4), (0, 1), 11, (15, 1)),
    (64, 21, (-5, -5), (0, 1), 15, (19, 1)),
    (78, 7, (-1, -1), (0, 1), 31, (36, 3)),
    (80, 1, (0,), (0,), 31, (38, 4)),
    (90, 5, (-1,), (0,), 36, (41, 2)),
    (94, 11, (-1, -1), (0, 1), 35, (41, 3)),
    (109, 4, (-2,), (0,), 47, (53, 3)),
    (115, 2, (0,), (0,), 44, (52, 5)),
)


def entrance(b, floors, g):
    c, C = min(floors), max(floors)
    assert 0 <= C-c <= 1 and 4*c >= -b and C <= (b+2)//3
    assert g-C >= 3 and C-c+5 <= b
    assert c >= 0 or c+b-1 >= (b+1)//2+8
    gap = g-c
    alternating = C > c >= 0 and all(
        v != floors[i-1] for i, v in enumerate(floors))
    if alternating:
        assert c >= 0
        if gap >= 6:
            r = Q(7, 9)
            assert r**gap/(1-r) <= 1
            for u, v in ((1, 3), (2, 2)):
                assert 1-r+r**(-u)*(1-r**v) < 1-r**b
        else:
            exclusion(b, gap, 1, 3, 3)
            exclusion(b, gap, 2, 2, 3)
    elif b in (14, 16, 18):
        u = C-c+2
        exclusion(b, gap, u, u, 4 if b == 14 else 3)
    else:
        weight(b, gap, C-c+2)
    return alternating


def verify(cases, graph, ordered, words, center, jobs):
    tasks, tests, alternating = set(), set(), []
    prices, requests = {}, []
    for b, x, floors, chosen, g, price in cases:
        ell = dict(cycles(b))[x]
        assert len(floors) == gcd(ell, b**3) == gcd(ell, b**4)
        if entrance(b, floors, g):
            alternating.append((b, x))
        c, C = min(floors), max(floors)
        for i, a in enumerate(floors):
            tasks.add((b, x, ell, 0, i, a, 4, 1, 1))
            for A in {a, C}:
                if i in chosen and (A == a or b == 18):
                    tests.add((b, x, ell, i, A, int(A != a)))
                    tasks.add((b, x, ell, 4, 0, A, 14, 1, 1))
                else:
                    tasks.add((b, x, ell, 1, i, A, 4, 1, 1))
                    tasks.add((b, x, ell, 3 if b < 22 else 2, 0, A, 4, 1, 1))
        if price:
            prices[b,x] = (ell, g, price)
        for direction, size in [(1, 3 if b < 22 else 2), (0, 4)]:
            if not direction and price:
                continue
            requests.append((b, x, direction, size, *parameters(b, size)[-2:]))

    needed = {(b, x): (dict(cycles(b))[x], min(floors), g)
              for b, x, floors, _, g, _ in cases}
    assert len(needed) == len(cases)
    print("Cycles, alternating", len(cases), alternating, flush=True)
    targets = {q[:3]: q[3:] for q in requests}
    for row in execute(graph, requests, jobs):
        b, x, ell, sign, k, value, edges = row
        size, width, cap = targets.pop((b, x, sign))
        period, c, g = needed[b,x]
        assert k == size and ell == period and 0 < value <= cap and edges > 0
        r, L, eps = parameters(b, k)[:3]
        if not sign:
            assert (1-eps)*value*r**(g-1) > UNIT*L**(k-1)
        elif b < 22:
            assert reverse_gap(b, c, value, b) >= 0
            assert 7*(b-1)+1+b//4 < Q(b**4, 40)
        else:
            assert reverse_ratio(b, k, 1)*value > UNIT*r**c
            assert 7*(b-1)+1+b//4 < Q(b**4, 100)
            assert 6*(b-1)+1+b//4 < Q(b**3, 100)
    assert not targets
    rows = [(b, x, *val[-1]) for (b, x), val in prices.items()]
    for b, x, n, g in execute(ordered, rows, jobs, "selected"):
        period, need, _ = prices.pop((b, x))
        assert n == period and g >= need
    assert not prices
    print("Graphs, ordered potentials", len(requests), len(rows), flush=True)

    summary = execute(center, sorted(tests, key=lambda t: -t[0]**3*t[2]), jobs)
    for row in summary:
        tests.remove(row[:6])
        b, _, n = row[:3]
        assert row[-3] == 14*(n//gcd(n, b**3)) and row[-1] > 0
    assert not tests
    if summary:
        print("Cell tests, charts, largest list, least terminal lead",
              len(summary), sum(t[-3] for t in summary),
              max(t[-2] for t in summary), min(t[-1] for t in summary), flush=True)

    counts = Counter(t[3] for t in tasks)
    batch = sorted(tasks, key=lambda t: -t[0]**4*t[2])
    for row in execute(words, batch, jobs):
        assert len(row) == 11 and row[-1] == 1, row
        assert row[-2] == gcd(row[2], row[0]**4)
        tasks.remove(row[:9])
    assert not tasks
    print("Clock tests by role", sorted(counts.items()), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 8))
    parser.add_argument("--base", type=int)
    args = parser.parse_args()
    cases = [q for q in CASES if args.base is None or q[0] == args.base]
    if not cases or args.jobs < 1:
        parser.error("Choose a listed base and a positive worker count.")
    with TemporaryDirectory() as folder:
        def compile_one(name, filename):
            exe = Path(folder)/(name + (".exe" if os.name == "nt" else ""))
            build(exe, filename)
            return exe
        graph = compile_one("graph", "block_potentials.c")
        ordered = compile_one("ordered", "verify_ordered_charge.c")
        words = compile_one("words", "../rivers/orbit_words.c")
        center = compile_one("cells", "../rivers/centered_cells.c")
        verify(cases, graph, ordered, words, center, args.jobs)


if __name__ == "__main__":
    main()
