"""Compare direct and memoized finite replay on PhaseCover proposals.

Only digit comparisons are timed. The extra phase and weight checks retain
the same status and scope as in verify_phase_cover.py.
"""
import argparse
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

sys.dont_write_bytecode = True
from verify_phase_cover import (
    BAND, SAMPLES, HERE, programs, build, inventory, search, parallel, stamp
)


def costs(input_rows, all_phases):
    for x in input_rows:
        lower, upper = (x[8], x[8]) if all_phases else x[-2:]
        yield (lower+2*upper)*x[0]**2, x


def independent(checker, data, full, jobs):
    cases = [(w, (int(full), *x[:8])) for w, x in costs(data, full)]
    results = parallel(checker, cases, jobs)
    assert len(results) == len(cases)
    expected = {}
    for mode, b, y, ell, nl, nh, lsteps, usteps, rsteps in results:
        assert mode == full and 1 <= nl <= ell and 1 <= nh <= ell
        expected[b, y] = (lsteps, usteps, rsteps)
    assert len(expected) == len(cases)
    return expected


def measure(exe, mode, data, expected, full, jobs):
    cases = [(w, (*x[:6], *((0, 0) if full else x[6:8]), 7))
             for w, x in costs(data, full)]
    t = perf_counter()
    results = parallel(exe, cases, jobs)
    stamp(mode, t)
    assert len(results) == len(expected)
    counters = [0]*12
    for b, y, *stats in results:
        assert len(stats) == 12
        total = tuple(stats[j+2]+stats[j+3] for j in (0, 4, 8))
        assert total == expected[b, y]
        counters = [x+y for x, y in zip(counters, stats, strict=True)]
    total = sum(counters[2::4])+sum(counters[3::4])
    skipped = sum(counters[2::4])
    hits = sum(counters[::4])
    print("blocks reused", hits, "steps reused", skipped, "of", total)
    if mode == "direct":
        assert hits == skipped == 0
    else:
        assert hits and hits <= skipped <= 32*hits
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", action="store_true")
    parser.add_argument("--all-phases", action="store_true")
    parser.add_argument("--recheck", action="store_true",
                        help="recompute and compare every reused output")
    parser.add_argument("--jobs", type=int, choices=range(1, 13), default=12)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    with TemporaryDirectory(prefix="digital_river_") as dirname:
        tmp = Path(dirname)
        order, phase, solver, checker, *_ = programs(tmp, args.samples)
        src = (HERE/"digit_blocks.c").read_text(encoding="ascii")
        executables = {
            "direct": build(tmp, "direct", "#define NOCACHE\n"+src),
            "memo": build(tmp, "memo", src),
        }
        if args.recheck:
            executables["recheck"] = build(tmp, "recheck", "#define RECHECK\n"+src)
        data, _ = inventory(order, phase, SAMPLES if args.samples else BAND, args.jobs)
        good, left = search(solver, data, args.jobs)
        assert (len(good), len(left)) == ((297, 0) if args.samples else (709, 33))
        for full in ([False, True] if args.all_phases else [False]):
            print("All rotations" if full else "Cover rotations")
            expected = independent(checker, good, full, args.jobs)
            results = {mode: measure(exe, mode, good, expected, full, args.jobs)
                       for mode, exe in executables.items()}
            if args.recheck:
                assert results["recheck"] == results["memo"]


if __name__ == "__main__":
    main()
