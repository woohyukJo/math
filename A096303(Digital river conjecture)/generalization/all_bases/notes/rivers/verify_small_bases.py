"""Coverage check for the five finite lists in SmallBases.

Enumerate orbits modulo the odd part independently of the full-modulus
enumeration used by the word tests. Use --all to replay every certificate.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys

import verify_centered_cells
import verify_missed_cell
import verify_neighbor_floors
import verify_orbit_windows
import verify_short_carry

LO, HI = 11, 127


def representatives(b):
    D = b-1
    step = D & -D
    m = D//step
    left = set(range(1, m))
    while left:
        start = min(left)
        u, length = start, 0
        while u in left:
            left.remove(u)
            length += 1
            u = 2*u % m
        assert u == start
        yield step*start, length


def inventory():
    labels = {(b, x): ell for b in range(LO, HI+1) for x, ell in representatives(b)}
    assert sum(labels.values()) == sum(
        (b-1)//((b-1) & -(b-1))-1 for b in range(LO, HI+1))
    covered = {}
    sources = (
        ("FiveSteps", verify_short_carry.CASES),
        ("OrbitWindows", verify_orbit_windows.load()),
        ("NeighborFloors", verify_neighbor_floors.CASES),
        ("CenteredCells", verify_centered_cells.CASES),
        ("MissedCell", [(verify_missed_cell.B, verify_missed_cell.X)]),
    )
    for name, rows in sources:
        for b, d, *_ in rows:
            assert (b, d) in labels and (b, d) not in covered, (b, d, name)
            covered[b,d] = name
    assert covered.keys() == labels.keys(), sorted(labels.keys()-covered.keys())
    print("Bases, labels, nonzero residues", (LO, HI), len(labels), sum(labels.values()))
    print("By proof", dict(Counter(covered.values())), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Choose a positive worker count.")
    inventory()
    if args.all:
        workers = ["--jobs", str(args.jobs)]
        for module, extra in (
            (verify_short_carry, workers),
            (verify_neighbor_floors, []),
            (verify_centered_cells, workers),
            (verify_missed_cell, []),
            (verify_orbit_windows, ["--words", *workers]),
        ):
            path = Path(module.__file__).resolve()
            print("Running", path.name, flush=True)
            subprocess.run([sys.executable, "-B", str(path), *extra], check=True)
        chain = Path(__file__).resolve().with_name("verify_entrance_chain.py")
        subprocess.run([sys.executable, "-B", str(chain)], check=True)


if __name__ == "__main__":
    main()
