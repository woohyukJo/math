"""End-to-end run using contiguous relaxation and two-digit phase covers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

sys.dont_write_bytecode = True
from verify_phase_cover import (
    BAND, SAMPLES, HERE, programs, build, inventory, search, replay, finish, stamp
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 13), default=12)
    parser.add_argument("--samples", action="store_true")
    parser.add_argument("--compare", action="store_true",
                        help="also recompute the original scalar proposal search")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    bases = SAMPLES if args.samples else BAND
    with TemporaryDirectory(prefix="digital_river_") as name:
        tmp = Path(name)
        reference, phase, solver, checker, *other = programs(tmp, args.samples)
        packed = build(tmp, "packed", (HERE/"packed_charge.c").read_text(encoding="ascii"))
        start = perf_counter()
        data, rows = inventory(packed, phase, bases, args.jobs)
        good, left = search(solver, data, args.jobs)
        replay(checker, good, args.jobs, False)
        if args.samples:
            assert (len(good), len(left)) == (297, 0)
            print("Timing samples only. No interval claim.")
        else:
            assert (len(good), len(left)) == (709, 33)
            finish(other[0], phase, rows, good, left, tmp, args.jobs)
        stamp("Packed run excluding compilation and optional comparison", start)
        if args.compare:
            print("Original proposal search")
            old, original_rows = inventory(reference, phase, bases, args.jobs)
            assert data == old
            def ordered(table):
                return [(b, y, l, g, p, m) for b, y, l, _, g, _, _, p, m in table]
            assert ordered(rows) == ordered(original_rows)
            print("Ordered values and proposed parameters agree on", len(rows), "labels.")


if __name__ == "__main__":
    main()
