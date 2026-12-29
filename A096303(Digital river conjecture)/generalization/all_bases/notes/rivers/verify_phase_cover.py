"""Test the PhaseCover witnesses and compare sparse with full replay.

The default run reuses the proof for 128..256. The optional sample mode
measures only the acceleration and does not claim another interval result.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from math import ceil, log, log1p
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
NOTES = HERE.parent
CMP, RIV = NOTES/"comparison", NOTES/"rivers"
sys.path.insert(0, str(CMP))
sys.path.insert(0, str(RIV))

from verify_ordered_charge import cycles
from verify_radix_band import orbits, window

BAND = list(range(128, 257))
SAMPLES = sorted([*range(318, 322), *range(382, 386), *range(446, 450),
                  *range(510, 514), 591, 639, 641, 537, 563, 587, 603, 623,
                  651, 687, 707, 731, 789, 853, 917, 981, 1013, 1021])


def saved(path, data):
    path.write_text(data, encoding="ascii")


def build(directory, name, source):
    src = directory/(name+".c")
    out = directory/(name+(".exe" if os.name == "nt" else ""))
    saved(src, source)
    sdk = Path.home()/".elan"/"toolchains"/"leanprover--lean4---v4.19.0"
    clang = sdk/"bin"/"clang.exe"
    if os.name == "nt" and clang.is_file():
        cc = [str(clang), "--sysroot="+str(sdk), "-fuse-ld=lld", "-DNO_HEADERS"]
    else:
        compiler = os.environ.get("CC") or shutil.which("cc") or shutil.which("clang")
        if not compiler:
            raise RuntimeError("Set CC to a C99 compiler.")
        cc = [compiler]
    subprocess.run([*cc, "-O3", "-std=c99", str(src), "-o", str(out)], check=True)
    return out


def programs(directory, samples):
    # Preserve the original inequalities and arithmetic. Only the chosen
    # inventory and array dimensions change in these temporary compilations.
    ordered = (CMP/"verify_ordered_charge.c").read_text(encoding="utf-8-sig")
    assert ordered.count("for(b=11;b<=BMAX;b++){") == 1
    assert ordered.count("BMAX=256,") == 1
    ordered = ordered.replace("for(b=11;b<=BMAX;b++){",
                              'while(scanf("%d",&b)==1){require(128<=b && b<=BMAX);')
    ordered = ordered.replace("BMAX=256,", "BMAX=1024,")
    ordered = '#ifdef NO_HEADERS'+"\nint scanf(const char *, ...);\n#endif\n"+ordered
    phase = (RIV/"verify_radix_band.c").read_text(encoding="utf-8-sig")
    assert phase.count("MAX_B = 546") == 1
    phase = phase.replace("MAX_B = 546", "MAX_B = 1024")
    result = [build(directory, "ordered", ordered),
              build(directory, "phase", phase)]
    for program in ("search_phase_cover", "replay_phase_cover"):
        result.append(build(directory, program,
                            (HERE/(program+".c")).read_text(encoding="utf-8-sig")))
    if not samples:
        unit = (CMP/"verify_digit_witness.c").read_text(encoding="utf-8-sig")
        assert unit.count("int main(void)") == 1
        unit = unit.split("int main(void)")[0]+r'''
#ifdef NO_HEADERS
int scanf(const char *, ...);
#endif
int main(void){
    int y;
    while(scanf("%d %d",&b,&y)==2) {
        check(b>=128 && b<=LIMIT);
        D=b-1;B=b*b;cube=b*B;
        for(int i=0;i<B;i++)dig[i]=i%b+i/b;
        check(y>0 && y<D && y%(D&-D)==0);
        l=0;
        int d=y;
        do{check(l<b);cycle[l++]=d;d=2*d%D;}while(d!=y);
        int cap,two,lower=bottom(&two),A=acquire(&cap);
        check(lower<=cap && cap<=A);
        printf("%d %d %d %d %d %d %d\n",b,y,l,lower,cap,A,two);
    }
    return 0;
}
'''
        result.append(build(directory, "fallback", unit))
    return result


def text(rows):
    return "".join(" ".join(map(str, row))+"\n" for row in rows)


def run(exe, rows):
    p = subprocess.run([str(exe)], input=text(rows), text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{exe.name} failed with {p.returncode}\n{p.stdout[-2000:]}")
    return [tuple(map(int, row.split())) for row in p.stdout.splitlines()]


def parallel(exe, cases, jobs):
    bins = [[] for _ in range(jobs)]
    sizes = [0]*jobs
    for size, row in sorted(cases, key=lambda p: -p[0]):
        i = min(range(jobs), key=sizes.__getitem__)
        bins[i].append(row)
        sizes[i] += size
    groups = [sorted(batch) for batch in bins if batch]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        answers = pool.map(lambda t: run(exe, t), groups)
        return sorted(value for batch in answers for value in batch)


def stamp(title, start):
    print(title, "seconds", round(perf_counter()-start, 3), flush=True)


def inventory(ordered, phase, bases, jobs):
    t = perf_counter()
    rows = parallel(ordered, [
        (b*((b-1)//((b-1) & -(b-1))-1), (b,)) for b in bases
    ], jobs)
    stamp("Ordered bounds", t)
    original = {(b, y): (n, max(6, g)) for b, y, n, _, g, *_ in rows}
    assert len(original) == len(rows)
    phase_inputs, raw = [], {}
    for b in bases:
        for cyc in cycles(b):
            y, length = cyc[0], len(cyc)
            n, g = original.pop((b, y))
            assert length == n
            G = orbits(b, n)
            phase_inputs.append((b, y, n, G, g))
            L = max(x for x in cyc if 2*x < b-1)
            raw[b, y] = (length, G, g, L)
    assert not original
    t = perf_counter()
    data = []
    for b, y, length, G, n, horizon, *f in run(phase, phase_inputs):
        ell, G0, g, L = raw.pop((b, y))
        assert length == ell and G == G0 and 1 <= n <= G
        assert 0 <= horizon < b*b and len(f) == G
        data.append((b, y, ell, n, g, L))
    assert not raw
    stamp("Phase tests", t)
    return sorted(data), rows


@cache
def weight_guess(b, p):
    # Only to propose an integer. Exact checks are below.
    lo, hi = 0, 10**7
    while hi-lo > 1:
        mid = (hi+lo)//2
        r = mid/10**7
        if (1-r**b)*r**p < 1-r:
            lo = mid
        else:
            hi = mid
    return lo/10**7


def minimum_domain(b, L):
    return max(L+3-(3*b)//5, (b+1)//2+10-b, 1-b//2)


def propose(b, n, g, L, C):
    if g-C < 6:
        return 10**6
    r = weight_guess(b, g-C)
    e = (log1p(r*r)-log1p(r**(b+n+1)))/(-log(r))-n-1
    d = min((b-n-5)//2, ceil(e)-1)
    c = max(minimum_domain(b, L), C-d)
    return c if c <= C else 10**6


def search(exe, data, jobs):
    t = perf_counter()
    cases = []
    for b, y, length, n, g, L in data:
        table = tuple(propose(b, n, g, L, C) for C in range(1-b//4, b//3+1))
        cases.append((b*b*(2+length/max(1, b//130)), (b, y, *table)))
    stamp("Proposal preparation", t)
    t = perf_counter()
    ans = parallel(exe, cases, jobs)
    stamp("Two-digit search", t)
    assert len(ans) == len(data)
    good, left = [], []
    t = perf_counter()
    for result, row in zip(ans, data, strict=True):
        b, y, ell, n, g, L = row
        a, z, c, C, count, m, kl, ku, length, code, trials, *stats = result
        assert (b, y, ell) == (a, z, length) and len(stats) == 8
        if not code:
            left.append(row)
            continue
        assert c <= C and 3*C <= b and 4*(C-1) >= -b
        assert min(kl, ku) >= 0 and max(kl, ku)*16 <= b
        assert c >= minimum_domain(b, L) and g-C >= 6 and c-1+kl <= 0
        # Independent rational powers and the adjacent integer prove the
        # minimum for this fixed weight and domain, relative to this C.
        assert window(b, n, g, c, C)
        assert c == minimum_domain(b, L) or not window(b, n, g, c-1, C)
        good.append(result)
    stamp("Exact window checks", t)
    print("Search outcomes", sorted(Counter(x[9] for x in ans).items()))
    print("Accepted", len(good), "of", len(data),
          "largest initial count / b", round(max(x[4]/x[0] for x in good), 6))
    print("Search steps", [sum(x[i] for x in ans) for i in (14, 15, 16)])
    return good, left


def replay(exe, good, jobs, full):
    t = perf_counter()
    cases = []
    for x in good:
        w = x[8]*3 if full else x[-2]+2*x[-1]
        cases.append((w*x[0]**2, (int(full), *x[:8])))
    out = parallel(exe, cases, jobs)
    stamp("All phases" if full else "Cover only", t)
    assert len(out) == len(good)
    for row, x in zip(out, good, strict=True):
        assert row[:4] == (int(full), x[0], x[1], x[8])
        assert row[4:6] == ((x[8], x[8]) if full else x[-2:])
    print("Phase counts and step counts",
          [sum(row[i] for row in out) for i in range(4, 9)])


def finish(exe, phase, orders, good, left, directory, jobs):
    t = perf_counter()
    extra = parallel(exe, [(ell*b*b, (b, y)) for b, y, ell, *_ in left], jobs)
    assert [x[:2] for x in extra] == [x[:2] for x in left]
    unit = sorted(extra+[(b, y, ell, c, C, C, c) for
                         b, y, c, C, _, _, _, _, ell, *_ in good])
    stamp("Legacy fallback for "+str(len(extra))+" labels", t)
    saved(directory/"orders.txt", text(orders))
    saved(directory/"units.txt", text(unit))
    t = perf_counter()
    p = subprocess.run([sys.executable, "-B", str(RIV/"verify_full_band.py"),
                        str(directory/"orders.txt"), str(directory/"units.txt"),
                        str(phase)], text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError(p.stdout[-2000:]+p.stderr[-2000:])
    assert "Covered all 742 nonzero cycles" in p.stdout
    print(p.stdout.splitlines()[-1])
    stamp("Legacy joint check", t)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counts", action="store_true",
                        help="print counts for one full pass without running any certificates")
    parser.add_argument("--samples", action="store_true",
                        help="run the 34 timing samples only")
    parser.add_argument("--all-phases", action="store_true",
                        help="also replay every rotation separately")
    parser.add_argument("--jobs", type=int, default=12, choices=range(1, 13))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    if args.counts:
        total = 0
        targets = {256: 674664896, 512: 11424606784, 1024: 183325394240,
                   2048: 2932929630016, 4096: 46920032799552}
        for b in range(128, 4097):
            d = b-1
            total += b*b*(d//(d & -d)-1)
            if b in targets:
                print(b, total)
                assert total == targets[b]
        return
    bases = SAMPLES if args.samples else BAND
    assert len(bases) == (34 if args.samples else 129)
    with TemporaryDirectory(prefix="phase_cover_") as name:
        directory = Path(name)
        order, phase, solver, checker, *other = programs(directory, args.samples)
        start = perf_counter()
        data, rows = inventory(order, phase, bases, args.jobs)
        good, left = search(solver, data, args.jobs)
        replay(checker, good, args.jobs, False)
        if args.samples:
            assert (len(data), len(left)) == (297, 0)
            print("Timing samples only. No interval claim.")
        else:
            assert (len(data), len(left)) == (742, 33)
            finish(other[0], phase, rows, good, left, directory, args.jobs)
        stamp("Total without compilation or optional replay", start)
        if args.all_phases:
            replay(checker, good, args.jobs, True)


if __name__ == "__main__":
    main()
