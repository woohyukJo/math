"""Exact finite tests for NeighborFloors. Python 3.10+ and C11."""
from fractions import Fraction as Q
from functools import cache
from math import gcd
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_orbit_windows import execute
from verify_short_carry import (DEPTH, Grid, UNIT, build, cycles, parameters,
                                reverse_gap)

# b, least stable representative, common coefficient, floors,
# indices with a separate early test, forward speed bounds (one or all),
# number of successive groups, mesh order.
CASES = (
    (15, 6, 1, (1, 1, 0), (2,), (6, 7, 7), 1, 3),
    (16, 3, 1, (1, 0, 0, 1), (1, 2), (7,), 1, 4),
    (22, 5, 2, (1, 1), (1,), (12,), 2, 3),
)
WEIGHTS = tuple(map(Q, (".4", ".75", ".85", ".97")))


@cache
def exclusion(b, speed_gap, excess, length, order):
    grids = [Grid(b, z, speed_gap, excess, order) for z in WEIGHTS]
    x = b**(DEPTH-1)
    for j in range(length*b**(order-1)):
        x = min(t.upper(x, j) for t in grids)
        assert x < b**DEPTH, (b, speed_gap, excess, length, j)
    upper = (x*10**6+b**DEPTH-1)//b**DEPTH
    print("Exclusion", b, speed_gap, excess, length, order, upper)
    return upper


def verify(case, graph, words):
    b, x, C, floors, optional, speeds, N, order = case
    ell = dict(cycles(b))[x]
    G = gcd(ell, b**4)
    assert len(floors) == G and 0 <= min(floors) <= max(floors) <= C <= 2
    d = min(floors)
    assert C-d == 1 and C <= (b+2)//3 and N+5 <= b
    fixed = {i for i, a in enumerate(floors) if a == C} | set(optional)
    assert min(floors[i] for i in fixed) == d
    assert all(any((i+j) % G in fixed for j in range(N)) for i in range(G))
    assert min(speeds)-C >= 3

    jobs = set()
    for i, a in enumerate(floors):
        jobs.add((b, x, ell, 0, i, a, 4, 1, 1))
        for A in {C, a} if i in optional else {C}:
            jobs.add((b, x, ell, 1, i, A, 4, 1, 1))
            jobs.add((b, x, ell, 3, 0, A, 4, 1, 1))
    count = len(jobs)
    for row in execute(words, sorted(jobs), 3):
        assert len(row) == 11 and row[-2:] == (G, 1), row
        jobs.remove(row[:9])
    assert not jobs

    def price(code, k):
        r, L, error, width, cap = parameters(b, k)
        out, = execute(graph, [(b, x, code, k, width, cap)], 1)
        assert out[:5] == (b, x, ell, code, k) and len(out) == 7
        assert 0 < out[5] <= cap and out[6] > 0
        return out[5], r, L, error

    slack = reverse_gap(b, d, price(1, 3)[0])
    assert slack >= 0
    print("Label, word tests, reverse slack", b, x, count, slack)
    if len(speeds) > 1:
        assert b % ell == 0 and len(speeds) == G == ell and len(fixed) == G
    for i, g in enumerate(speeds):
        code = 0 if len(speeds) == 1 else i+2
        cost, r, L, eps = price(code, 4)
        assert (1-eps)*cost*r**(g-1) > UNIT*L**3
    if len(speeds) == 1:
        u = C-d+N+1
        exclusion(b, speeds[0]-d, u, u, order)
    else:
        exclusion(b, min(speeds)-d, C-d, C-d+2, order)
        for i, g in enumerate(speeds):
            a, next_a = floors[i], floors[(i+1) % G]
            exclusion(b, g-a, C+2-a, C+2-next_a, order)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    with TemporaryDirectory() as folder:
        def compile_one(name, source):
            exe = Path(folder)/(name + (".exe" if os.name == "nt" else ""))
            build(exe, source)
            return exe
        graph = compile_one("graph", "block_potentials.c")
        words = compile_one("words", "../rivers/orbit_words.c")
        for case in CASES:
            verify(case, graph, words)


if __name__ == "__main__":
    main()
