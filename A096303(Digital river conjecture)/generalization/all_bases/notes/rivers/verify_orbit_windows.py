"""Integer certificates for OrbitWindows. Omit --words to check the scalar
inequalities and the graph certificates separately from the clock words."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from functools import cache
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_short_carry import UNIT, build, cycles, parameters

ROOT = Path(__file__).resolve().parent


def parse_group(token, C):
    # Store just one signed word per group. The optional prefix is the
    # separate peak floor. A C before the code selects the common price.
    fields = token.split(",")
    if len(fields) == 1:
        return C, C, int(token)
    lower, code = fields
    a = int(lower)
    assert a < C
    return (a, C, int(code[1:])) if code.startswith("C") else (a, a, int(code))


def load():
    rows = {}
    data = (ROOT / "orbit_windows.txt").read_text("ascii").splitlines()
    for line in data:
        w = line.split()
        b, x, C, g, p, m, k = map(int, w[:7])
        assert 22 <= b <= 127 and (b, x) not in rows and k in (2, 3)
        ell = dict(cycles(b))[x]
        parts = [parse_group(u, C) for u in w[7:]]
        assert len(parts) == gcd(ell, b**4) and all(len(t) == 3 for t in parts)
        assert 0 <= p <= b//2 and 1 <= m <= 9 and (p or m in (3, 4))
        assert -b//4 <= C <= (b+2)//3 and 0 < g <= b
        rows[b,x] = (ell, C, g, p, m, k, parts)
    return rows


def blocked(parts):
    # A common coefficient equal to the proven floor is automatic.
    return max(map(len, ("".join("0" if a == 0 else "1" for a in parts)*2).split("1")))


def has_weight(b, gap, U, z):
    d = 10000
    return ((d**b-z**b)*z**gap <= (d-z)*d**(b+gap-1)
            and d**(b+U)+z**(b+U) < (d+z)*d**(b-1)*z**U)


@cache
def weight(b, gap, U):
    lo, hi = 0, 10000
    while lo+1 < hi:
        z = (lo+hi)//2
        if (10000**b-z**b)*z**gap <= (10000-z)*10000**(b+gap-1):
            lo = z
        else:
            hi = z
    assert lo and has_weight(b, gap, U, lo), (b, gap, U)
    return lo


def entrance(b, C, g, parts):
    known = [int(a == A) for a, A, _ in parts]
    assert any(known)
    N = blocked(known)+1
    bottom = min(a for a, _, _ in parts)
    assert bottom <= C and g-C >= 3
    assert bottom+b-2 >= (b+1)//2+8
    assert C-bottom+N+4 <= b
    for c in range(bottom, min(a for (a, _, _), good in zip(parts, known) if good)+1):
        weight(b, g-c, C-c+N+1)
    return N


@cache
def reverse_ratio(b, k, allowance):
    # All S-values below are multiplied by b^(3D). The three pieces
    # contribute according to the most significant differing digit.
    D = b-1
    base = b**D
    v = [D**i*b**(D-i) for i in range(b)]
    prefix = [0]
    for a in v:
        prefix.append(prefix[-1]+a)
    length = prefix[-1]
    def mass(n):
        h, w = divmod(n, b*b)
        j, i = divmod(w, b)
        assert 0 <= n < b**3 and 0 <= h < b
        return prefix[h]*length**2 + v[h]*(prefix[j]*length+v[j]*prefix[i])

    r, L, eps = parameters(b, k)[:3]
    assert L == Q(length, base)
    f, t = (1-eps).as_integer_ratio()
    num, den = 0, 0
    for j in range(b, b*b):
        beta = 975 if b < 32 else 990
        end = beta*j*(b if k == 2 else 1)//1000
        start = j+2 if k == 2 else (j+b+1)//b
        a = f*mass(end)-t*mass(start)
        y = t*mass(j+1+allowance)
        assert y > 0
        if not den or num*y > den*a:
            num, den = a, y
    return Q(num, den) / L**2


def execute(exe, tasks, jobs, *args, chunk=1):
    if not tasks:
        return []
    def part(block):
        data = "".join(" ".join(map(str, e))+"\n" for e in block).encode()
        raw = subprocess.check_output([exe, *args], input=data).splitlines()
        assert len(raw) == len(block)
        return [tuple(map(int, ln.split())) for ln in raw]
    answers = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(part, tasks[i:i+chunk]) for i in range(0, len(tasks), chunk)]
        for job in as_completed(futures):
            answers.extend(job.result())
    return answers


def graph_checks(rows, exe, charge, jobs):
    tasks, ordered = [], []
    need = {}
    for (b, x), (ell, C, g, p, m, k, parts) in rows.items():
        if p:
            ordered.append((b, x, p, m))
        for flag, size in ((1, k), (0, m)):
            if flag == 0 and p:
                continue
            *_, width, cap = parameters(b, size)
            tasks.append((b, x, flag, size, width, cap))
            need[b,x,flag] = (size, cap)
    outputs = execute(exe, sorted(tasks, key=lambda t: -t[0]**t[3]), jobs)
    gains, reverse = {}, {}
    for b, x, ell, flag, k, price, edges in outputs:
        size, cap = need.pop((b, x, flag))
        assert 0 < price <= cap and k == size and edges > 0
        assert ell == rows[b,x][0]
        r, L, eps = parameters(b, k)[:3]
        if flag:
            reverse[b,x] = Q(price, UNIT)
        else:
            g = rows[b,x][2]
            assert (1-eps)*price*r**(g-1) > UNIT*L**(k-1)
            gains[b,x] = g
    assert not need
    for b, x, ell, value in execute(charge, ordered, jobs, "selected", chunk=8):
        assert ell == rows[b,x][0] and (b, x) not in gains
        gains[b,x] = value
    assert all(gains[key] >= val[2] for key, val in rows.items())
    print("Graph tables and ordered certificates", len(tasks), len(ordered), flush=True)
    return reverse


def tasks_for(rows, reverse):
    tasks = set()
    margin = None
    for (b, x), (ell, C, g, p, m, k, parts) in rows.items():
        r = Q(b-1, b)
        for i, (a, A, tag) in enumerate(parts):
            assert 4*a >= -b and a <= A <= C and C-A < b-1
            tasks.add((b, x, ell, 0, i, a, 4, 1, 1))
            depth, units = divmod(tag, 100)
            e, delay = divmod(units, 10)
            assert 4 <= depth <= 16 and 1 <= e <= 3 and 1 <= delay <= 5
            ratio = reverse_ratio(b, k, e)*reverse[b,x]/r**A
            margin = ratio if margin is None else min(margin, ratio)
            assert ratio > 1, (b, x, i, A, k, e, ratio)
            if A == C:
                tasks.add((b, x, ell, 1, i, A, depth, e, delay))
            else:
                tasks.add((b, x, ell, 6, i, A, depth, e, delay, C))
            tasks.add((b, x, ell, 2, 0, A, depth, e, delay))
    print("Least large-carry ratio in millionths", margin*10**6//1, flush=True)
    return tasks


def work(exe, tasks, jobs):
    ordered = sorted(tasks, key=lambda t: t[0]**4*(t[2]//gcd(t[0]**4, t[2]))
                     if t[3] != 2 else t[0]**3, reverse=True)
    hits = [0, 0, 0]
    refined = shared = 0
    extended = set()
    groups = 0
    for z in execute(exe, ordered, jobs):
        assert z[:-2] in tasks, z
        if z[3] == 0 and z[-1] == 0:
            # The larger initial ceiling must apply to the entire group.
            b, x, ell, _, i, a, h, e, j, G, _ = z
            groups += 1
            for p in range(i, ell, G):
                extended.add((b, x, ell, 5, p, a, h, e, j))
        else:
            assert z[-1] == 1 or (z[3] == 0 and z[-1] == 2), z
        refined += int(z[-1] == 2)
        tasks.remove(z[:-2])
        assert z[-2] == gcd(z[2], z[0]**4)
        if z[3] == 6:
            shared += 1
        hits[1 if z[3] == 6 else z[3]] += 1
    assert not tasks
    count = len(extended)
    for z in execute(exe, sorted(extended, reverse=True), jobs):
        assert len(z) == 11 and z[-1] == 1 and z[9] == gcd(z[2], z[0]**4), z
        extended.remove(z[:9])
    assert not extended
    print("Extended upper groups and phases", groups, count, flush=True)
    print("Upper words, lower certificates and recovery tests", hits, flush=True)
    print("Upper words using exact initial images", refined, flush=True)
    print("Lower words shared with a higher coefficient", shared, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=min(10, os.cpu_count() or 1))
    p.add_argument("--words", action="store_true")
    p.add_argument("--lo", type=int, default=22)
    p.add_argument("--hi", type=int, default=127)
    args = p.parse_args()
    if args.jobs < 1:
        p.error("Choose a positive number of workers.")
    data = {key: value for key, value in load().items() if args.lo <= key[0] <= args.hi}
    assert data
    counts = defaultdict(int)
    for (b, x), (ell, C, g, p, m, k, parts) in data.items():
        n = entrance(b, C, g, parts)
        counts[n] += 1
    print("Labels and required run lengths", len(data), sorted(counts.items()), flush=True)
    with TemporaryDirectory() as folder:
        def compile_one(name, source):
            exe = Path(folder)/(name + (".exe" if os.name == "nt" else ""))
            build(exe, source)
            return exe
        graph = compile_one("potential", "block_potentials.c")
        order = compile_one("ordered", "verify_ordered_charge.c")
        reverse = graph_checks(data, graph, order, args.jobs)
        tasks = tasks_for(data, reverse)
        if args.words:
            work(compile_one("words", "../rivers/orbit_words.c"), tasks, args.jobs)
        else:
            print("Use --words to run the integer words as well.")


if __name__ == "__main__":
    main()
