"""Integer and rational tests for MissedCell in base 127."""
from fractions import Fraction as Q
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_orbit_windows import execute, reverse_ratio
from verify_short_carry import UNIT, build, cycles, parameters


B, X, A, C = 127, 2, -2, -1
D = B-1
P, M = 33, 2
G = 28


def power_test():
    r, L, _, _, _ = parameters(B, 2)
    width = M+3
    err = Q(width, B)+Q(4*(width+1), B*B)
    assert 0 < P <= B//2 and 1 <= M <= 5
    assert r**(P-G+1) <= 1-err
    assert 1/L**2+r**(P-A)*(1+r/L) < 1-err
    z = Q(9, 10)
    assert (1-z**B)*z**(G-C) <= 1-z
    assert 1/z**3+z**B < 1+z**3
    assert A+D-1 >= (B+1)//2+8 and C == A+1
    assert 16*D < B**2 and 8*D < B**2//2
    print("Early exclusion margin in millionths",
          (1-err-1/L**2-r**(P-A)*(1+r/L))*10**6//1, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert dict(cycles(B))[X] == 6 and B % 6 == 1
    power_test()
    with TemporaryDirectory() as folder:
        def compile_one(name, source):
            exe = Path(folder)/(name + (".exe" if os.name == "nt" else ""))
            build(exe, source)
            return exe
        missed = compile_one("missed", "../rivers/missed_cell.c")
        raw = subprocess.check_output([missed]).splitlines()
        assert len(raw) == 7
        for p, line in enumerate(raw[:6]):
            phase, start, j, last = map(int, line.split())
            assert phase == p and 1 <= j <= 6 and last == 68
            print("Phase, remaining state, block, excess", p, start, j, last)
        print("Distinct cell evaluations", int(raw[-1]), flush=True)

        charge = compile_one("charge", "verify_ordered_charge.c")
        row, = execute(charge, [(B, X, P, M)], 1, "selected")
        assert row[:3] == (B, X, 6) and row[3] >= G

        graph = compile_one("graph", "block_potentials.c")
        r, L, eps, width, cap = parameters(B, 2)
        data, = execute(graph, [(B, X, 1, 2, width, cap)], 1)
        assert data[:5] == (B, X, 6, 1, 2) and data[6] > 0
        assert 0 < data[5] <= cap and reverse_ratio(B, 2, 2)*data[5] > UNIT*r**C
        assert 6*D+1+Q(B, 4) < Q(B**3, 100)

        words = compile_one("words", "../rivers/orbit_words.c")
        tasks = {(B, X, 6, role, 0, C, 4, 2, 1) for role in (1, 2)}
        for row in execute(words, sorted(tasks), 2):
            assert row[9:] == (1, 1)
            tasks.remove(row[:9])
        assert not tasks
        print("Ordered potential, reverse graph and common exit passed")


if __name__ == "__main__":
    main()
