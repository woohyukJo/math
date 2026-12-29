"""Shorter spatial smoothing and interval budgets in ClockComparison."""
import argparse
from fractions import Fraction as Q
from math import isqrt
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_centered_average import charge, mass
from verify_frequency_grid import PI, groups, envelope, combine, compute, tail, build

B = 2**28
K = 104
W = Q("1.74")
L = Q("7.3")
FEES = (100, 260)
BOUNDS = {
    1: (120, 334, 126, 337),
    32: (113, 311, 117, 318),
    64: (106, 292, 111, 299),
    128: (96, 264, 102, 273),
}
MEANS = [(32, 68, 14), (64, 43, 22), (128, 27, 34), (192, 21, 44),
         (256, 17, 53), (320, 15, 60), (384, 13, 68), (448, 12, 75),
         (512, 11, 81), (576, 10, 87), (640, 9, 93), (768, 8, 105),
         (896, 7, 115), (1024, 7, 125), (1200, 6, 138), (1500, 5, 158),
         (2000, 4, 188), (3000, 3, 239), (4000, 3, 284), (4750, 2, 314),
         (5500, 2, 338)]
COSTS = [(1, 14, 114, 10050), (32, 22, 109, 9730),
         (64, 34, 105, 9500), (128, 44, 100, 9180)]


def grid_test(workers):
    families = groups()
    pairs = sorted({(g, m) for group in families.values() for g, m, index in group})
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/("grid.exe" if os.name == "nt" else "grid")
        build(exe)
        maxima = compute(pairs, workers, exe, envelope(K, 84, W, L))
        combine(families, maxima, BOUNDS, FEES)


def estimates():
    assert isqrt(B)//8 == 2048
    assert Q(4*2**15*2049, 2048) < 525000
    assert 2*W/2048+(33*W+Q("1.5")*L)/PI+Q(".1") < 22
    assert Q(1, 24)+Q(6, 256*isqrt(B))+Q(220, isqrt(B)) < Q(".1")
    assert Q(128**2*4*K*K, isqrt(B)**3)/PI+Q(12, isqrt(B)) < Q(".01")
    assert Q(10*2*K, B) < Q(".01")
    assert Q(4, isqrt(128*B)) < Q(".01")/(2*Q(22, 7))
    assert 1/(K*PI)+Q(3, 4*isqrt(B))+Q(10, B) < Q(".00311")
    for high, h, d in MEANS:
        assert 1/(h*PI)+high*mass(h)/isqrt(B) < Q(d, 1000), high
    print("mean intervals", len(MEANS))
    for p, d, c, eta in COSTS:
        v, cutoff, i = charge(p, Q(d, 1000), bounds=BOUNDS, fixed=Q(22))
        assert v < c
        assert 1/(K*PI)+Q(c, isqrt(B))+Q(100, B) < Q(eta, 10**6)
        assert 1/(K*PI)+Q(c, isqrt(2*B))+Q(100, B) < Q(".0081")
        print("P, cost ceiling, worst input interval in twentieths", p, c, i)
    var = Q("1.01")*Q("33.4")/(2*PI*Q("1.5"))+Q(".01")
    assert Q("1.5")*12+Q(".01")+22+Q("1.12")*var < 45


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="recompute the C interval bounds")
    parser.add_argument("--jobs", type=int, default=min(14, os.cpu_count() or 1))
    args = parser.parse_args()
    tail(K, FEES)
    if args.grid:
        grid_test(args.jobs)
    estimates()
