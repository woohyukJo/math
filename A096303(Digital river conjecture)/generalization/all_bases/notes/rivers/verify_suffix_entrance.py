"""Uniform last-hold tests in bases 128 through 256."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_radix_band import cycles, orbits, weight
from verify_frequency_grid import build


def broad(b, g, lo, C):
    r = weight(b, g-C)
    h = C-lo
    assert 0 < r < 1 and (1-r**b)*r**(g-C) <= 1-r
    return r**(-h-2)+r**(b-h) < 1+r*r


def late(b, speed, unit, C, j, d, post, extra):
    p = speed-unit
    r = weight(b, p)
    assert 0 < r < 1 and (1-r**b)*r**p <= 1-r
    assert (1-r**b)*r**(unit-d) >= 1-r
    assert b*b//2-(b+2)//3 >= 2*p
    return r**(d-C-j)+r**(b+d-unit) < r**(d-post)+r**extra


def suffixes(N, mins, G0):
    G = len(mins)
    for k in range(N-1, 0, -1):
        for f in range(G):
            if all(mins[(f+j)%G] for j in range(k)):
                yield ((f+1)%G0, (f+2)%G0, mins[f], k+2, 0 if k == N-1 else 2)


def check_cycle(b, x, ell, G, g, low, top, C, N, mins):
    G0 = gcd(ell, b**4)
    assert G%G0 == 0 and len(mins) == G and g >= C+6
    assert 1 <= N <= G and low <= top <= C
    assert all(t == 0 or g <= t <= b//2+2 for t in mins)
    d = low
    while not broad(b, g, d, C):
        d += 1
        assert d <= min(1, top), (b, x)
    floors = [d]*G0
    front = list(suffixes(N, mins, G0))
    for i, v, F, j, w in front:
        while not late(b, F, top, C, j, floors[i], floors[v], w):
            k = i if floors[i] <= floors[v] else v
            floors[k] += 1
            assert floors[k] <= min(1, top), (b, x, i, v, floors)
    d = min(floors)
    m = C-d
    assert broad(b, g, d, C)
    assert g-d > 2*m+4 and 2*m+N+5 <= b
    assert 1000*(m+N+1) < 139*b, (b, x, m, N)
    for i, v, F, j, w in front:
        assert late(b, F, top, C, j, floors[i], floors[v], w)
    return [(b, x, ell, i, a-1) for i, a in enumerate(floors) if a > low], len(front)


def lines(data):
    return [tuple(map(int, r.split())) for r in data.splitlines()]


def batch(exe, inputs):
    text = "".join(" ".join(map(str, row)) + "\n" for row in inputs)
    output = lines(subprocess.check_output([exe], input=text.encode("ascii")))
    assert len(output) == len(inputs)
    return output


def verify(ordered, unit, phase, upper):
    fast, bounds = {}, {}
    for b, x, ell, base, g, *_ in lines(ordered):
        if b >= 128:
            assert (b, x) not in fast and g >= base
            fast[b, x] = ell, max(6, g)
    for b, x, ell, low, top, C, first in lines(unit):
        assert (b, x) not in bounds and first <= low <= top <= C
        bounds[b, x] = ell, low, top, C

    args, records = [], []
    for b in range(128, 257):
        for cycle in cycles(b):
            x, ell = cycle[0], len(cycle)
            k, g = fast.pop((b, x))
            h, low, top, C = bounds.pop((b, x))
            assert k == h == ell
            assert 5*(max(t for t in cycle if 2*t < b-1)+3-low) <= 3*b
            assert C <= (b+2)//3 and low+b-2 >= (b+1)//2+8
            args.append((b, x, ell, orbits(b, ell), g))
            records.append((low, top, C))
    assert len(records) == 742 and not fast and not bounds

    total = 0
    requests = []
    for arg, record, raw in zip(args, records, batch(phase, args), strict=True):
        b, x, ell, G, g = arg
        assert raw[:4] == arg[:4]
        N, horizon = raw[4:6]
        assert 0 <= horizon <= 80*b < b*b
        rows, count = check_cycle(*arg, *record, N, raw[6:])
        total += count
        requests.extend(rows)
    print("Cycles, groups, possible suffixes", len(records),
          sum(r[3] for r in args), total, flush=True)

    cells = 0
    for q, row in zip(requests, batch(upper, requests), strict=True):
        assert len(row) == 8 and row[:5] == q
        ref, peak, count = row[5:]
        assert -2*(q[0]-1) <= ref < q[-1] and 0 <= peak <= q[0] and count > 0
        cells += count
    print("Additional group bounds, tested cells", len(requests), cells, flush=True)
    assert len(requests) == len(set(requests))
    print("Every cycle passed the same three inequalities.", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse", nargs=2, type=Path, metavar=("ORDERED", "UNIT"),
                        help="Reuse the two full baseline outputs of RadixBand.")
    args = parser.parse_args()
    sources = {"inverse": "../rivers/verify_radix_band.c",
               "upper": "../rivers/group_floors.c"}
    if not args.reuse:
        sources.update(ordered="verify_ordered_charge.c", unit="verify_digit_witness.c")
    with TemporaryDirectory() as tmp:
        programs = {}
        for key, source in sources.items():
            programs[key] = Path(tmp)/(key + (".exe" if os.name == "nt" else ""))
            build(programs[key], source)
        if args.reuse:
            print("Reusing speed and exit data. Only the remaining tests are run.")
            data = [p.read_bytes() for p in args.reuse]
        else:
            with ThreadPoolExecutor(2) as pool:
                data = list(pool.map(lambda k: subprocess.check_output([programs[k]]),
                                     ("ordered", "unit")))
        verify(*data, programs["inverse"], programs["upper"])


if __name__ == "__main__":
    main()
