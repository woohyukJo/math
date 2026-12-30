"""Small consistency checks for the article and its pinned proof data.

Python 3.10+, standard library. This is not a replacement for any of the
large range checks or the mathematical proofs in the technical supplement.
"""
from __future__ import annotations

import argparse
from array import array
import ast
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, lcm
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
TITLE = "MeetingInEveryBase"
TEX = (HERE / (TITLE + ".tex")).read_text(encoding="utf-8")
REV = re.search(r"\\newcommand\{\\rev\}\{(\w{40})\}", TEX)[1]
LEAN = "generalization/all_bases/lean/Classification/General/"


def source(path: str) -> bytes:
    """Read the archive copy or the exact Git object in a repository checkout."""
    if (HERE / "REVISION.txt").exists():
        assert (HERE / "REVISION.txt").read_text().strip() == REV
        return (HERE / path).read_bytes()
    if len(HERE.parents) > 3 and (HERE.parents[3] / "generalization").is_dir():
        root = HERE.parents[3]
        pref = subprocess.check_output(["git", "rev-parse", "--show-prefix"],
                                       cwd=root, text=True).strip()
        return subprocess.check_output(["git", "show", f"{REV}:{pref}{path}"], cwd=root)
    with ZipFile(HERE / (TITLE + "-companion.zip")) as archive:
        return archive.read(TITLE + "/" + path)


def first_meeting(x: int, y: int, drift: int) -> tuple[int, int, int]:
    i = j = 0
    while x != y:
        assert max(i, j) <= 1000
        if x < y:
            x += sum(map(int, str(x))) + drift
            i += 1
        else:
            y += sum(map(int, str(y))) + drift
            j += 1
    return i, j, x


def cycles(b: int) -> dict[int, int]:
    D = b - 1
    left = set(range(D & -D, D, D & -D))
    result = {}
    while left:
        x = min(left)
        y = x
        ell = 0
        while y in left:
            left.remove(y)
            y = (2*y) % D
            ell += 1
        assert y == x
        result[x] = ell
    return result


def examples() -> None:
    assert first_meeting(1, 5, 0) == (57, 52, 620)
    assert first_meeting(0, 4, 1) == (45, 40, 520)
    cases = [(2, 1, [1], 1, 1), (7, 3, [1, 2], 5, 9),
             (8, 7, [1, 3, 3], 19, 49), (10, 9, [1, 2, 6], 41, 81),
             (12, 11, [1, 10], 101, 121), (16, 15, [1, 2, 4, 4, 4], 53, 225)]
    for b, m, lengths, num, den in cases:
        seen = sorted([1] + list(cycles(b).values()))
        assert lengths == seen and sum(seen) == m
        assert Fraction(sum(x*x for x in seen), m*m) == Fraction(num, den)
        dense = f"{b} & {m} & " + ", ".join(map(str, seen)) + f" & {len(seen)} & "
        probability = f"${num}/{den}$" if den > 1 else "1"
        assert dense + probability in TEX
    print("Checked the two first intersections and six class distributions.")


def row_counts() -> None:
    data = source(LEAN + "ObstructionData.lean").decode("utf-8")
    data = re.sub(r"List\.replicate (\d+) (\[[\d,]*\])",
                  lambda m: "[" + ",".join([m[2]] * int(m[1])) + "]", data)
    pattern = r"⟨(\d+), (\d+), (\d+), (\d+), ⟨(\[.*?\]), (\[.*?\])⟩⟩"
    remaining = source(LEAN + "OrderedJobs.lean").decode("utf-8").split("def missing :")[1]
    missing = {(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", remaining)}
    inventory = {(b, x): ell for b in range(11, 257) for x, ell in cycles(b).items()}
    totals = [[0]*4 for _ in range(2)]
    blocks, speed = Counter(), Counter()
    for sb, sx, sl, sj, left, right in re.findall(pattern, data):
        b, x, ell, J = map(int, [sb, sx, sl, sj])
        assert inventory.pop((b, x)) == ell
        v = ell
        while (g := gcd(v, b)) > 1:
            v //= g
        G = ell // v
        column, later = ast.literal_eval(left), ast.literal_eval(right)
        assert G == len(column) == len(later)
        count = totals[int(b >= 128)]
        count[0] += 1
        count[1] += G
        count[2] += 2*G
        blocks[J] += 1
        if (b, x) in missing:
            missing.remove((b, x))
            bucket = "pending"
        else:
            bucket = "kernel" if b*ell <= 256 else "native"
        speed[bucket, 0] += 1
        speed[bucket, 1] += G
        if (b, x) == (154, 57):
            assert ell == G == 8 and J == 6
            assert later == [[53, 54], [76, 77], [], [75, 76, 77], [],
                             [76, 77], [76, 77], [76, 77]]
            assert [x*2**i % 153 for i in range(8)] == [57, 114, 75, 150, 147, 141, 129, 105]
        for j in range(2, J):
            if (b, x) == (154, 57):
                live = [i for i, S in enumerate(column) if S]
                assert live == [list(range(8)), [0, 1, 3, 5, 6, 7], [0, 5, 6], [5]][j-2]
            assert any(column)
            sites = sum(bool(S) for S in column)
            count[2] += sites
            if j >= 3:
                count[3] += sites
            shifted = column[1:] + column[:1]
            column = [[a for a in row if any(a <= t+1 for t in after)]
                      for row, after in zip(later, shifted)]
        assert not any(column)
    assert not inventory and not missing
    assert totals == [[400, 1278, 3621, 142], [742, 2618, 9396, 1542]]
    assert [blocks[j] for j in range(2, 11)] == [18, 906, 98, 44, 34, 18, 14, 1, 9]
    assert [[speed[t, i] for i in range(2)] for t in ["kernel", "native", "pending"]] == [
        [59, 95], [1038, 3679], [45, 122]]
    print("Recomputed the 1,142 cycle keys, all first empty columns and timing counts.")


def table(label: str) -> list[list[int]]:
    body = TEX.split("\\label{tab:" + label + "}")[1].split(r"\end{tabular}")[0]
    rows = []
    for line in body.splitlines():
        parts = [c.strip().removesuffix(r"\\").strip() for c in line.split("&")]
        if len(parts) > 1 and all(re.fullmatch(r"[0-9,]+", x) for x in parts[1:]):
            rows.append([int(x.replace(",", "")) for x in parts[1:]])
    assert rows and rows[-1] == list(map(sum, zip(*rows[:-1])))
    return rows


def inventory() -> None:
    """Count cycles by divisors and orders, without reading an orbit list."""
    limit = 2**23 - 1
    half = limit // 2 + 1
    # Slot n//2 holds data for the odd number n.
    least = array("I", [0]) * half
    order = array("I", [0]) * half
    phi = array("I", [0]) * half
    for p in range(3, isqrt(limit) + 1, 2):
        if least[p//2] == 0:
            for j in range((p*p)//2, half, p):
                if not least[j]:
                    least[j] = p
    order[0] = phi[0] = 1
    bands = [(257, 16383), (16384, 32767), (32768, 65535),
             (65536, 131071), (131072, 262143)]
    row_count = [0]*len(bands)
    den = orbit = rep = upper = short = long = 0

    for q in range(3, limit, 2):
        i = q//2
        p = least[i]
        if not p:
            # Start at phi(q) and divide out every removable prime factor.
            degree = totient = h = q-1
            while h > 1:
                r = 2 if h % 2 == 0 else (least[h//2] or h)
                while degree % r == 0 and pow(2, degree//r, q) == 1:
                    degree //= r
                while h % r == 0:
                    h //= r
        else:
            z = q // p
            while z % p == 0:
                z //= p
            if z > 1:
                t = (q//z)//2
                degree = lcm(order[t], order[z//2])
                totient = phi[t] * phi[z//2]
            else:
                # On a prime-power lift the order stays fixed or is multiplied by p.
                degree = order[(q//p)//2]
                if pow(2, degree, q) != 1:
                    degree *= p
                totient = q - q//p
        order[i], phi[i] = degree, totient
        assert degree and totient % degree == 0
        cycles_here = totient // degree
        if q < 2**18:
            for j, (lo, hi) in enumerate(bands):
                # lo <= 1+f*q <= hi
                row_count[j] += cycles_here * ((hi-1)//q - (lo-2)//q)
        if q < 2**22-1:
            den += 1
            orbit += cycles_here
            if degree % 2 == 0 and pow(2, degree//2, q) == q-1:
                rep += cycles_here
            else:
                assert cycles_here % 2 == 0
                rep += cycles_here // 2
        else:
            upper += 1
            if q+1 >= 40*degree:
                short += 1
            else:
                long += 1

    assert row_count == [p+w for p, w, extra in table("rows")[:-1]], row_count
    assert (den, orbit, rep) == (2097150, 309809439, 163728823), (den, orbit, rep)
    assert (upper, short, long) == (2097152, 772724, 1324428), (upper, short, long)
    print("Cycle counts in the five radix intervals", row_count)
    print("Lower denominators, orbits, reflection representatives", den, orbit, rep)
    print("Upper full denominators, short periods, remaining periods", upper, short, long)


def references_and_totals() -> None:
    labels = re.findall(r"\\label\{([^}]+)\}", TEX)
    used = re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", TEX)
    bib = re.findall(r"\\bibitem\{([^}]+)\}", TEX)
    refs = {k for z in re.findall(r"\\cite\{([^}]+)\}", TEX) for k in z.split(",")}
    assert len(labels) == len(set(labels)) and set(used) <= set(labels)
    assert len(bib) == len(set(bib)) and refs == set(bib)
    assert table("small")[-1] == [1142, 3896, 13017, 1684]
    assert table("rows")[-1] == [18940120, 609998, 641]
    assert sum(table("rows")[-1][:2]) == 19550118
    lower = table("den")
    assert lower[-1] == [2097150, 309809439]
    assert sum(r[0] for r in lower[:5]) == 1291665
    assert sum(r[0] for r in lower[5:-1]) == 805485
    assert 13170+951433+281430+78395 == 1324428 == 2**21-772724
    print("Checked section and bibliography keys, range-table totals and denominator partitions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so assertions are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true",
                        help="recount the denominator inventories by prime powers")
    args = parser.parse_args()
    examples()
    row_counts()
    references_and_totals()
    if args.inventory:
        inventory()
    print("Article consistency checks passed. The large comparison scans are separate.")
