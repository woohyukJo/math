"""Reproduce the interval bounds in FrequencyGrid with C and Python integers."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from math import factorial, isqrt, prod
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from verify_moving_frequency import PRIMES, S
from verify_slope_average import root_upper
from verify_tapered_average import denominator

HERE = Path(__file__).resolve().parent
N = D = 4096
K = 192
RATE = 48
STEP = 8
SQ = 2**40
SCALE = 2**20
TOP = 2**34
PI = Q("3.14159")
W, L = Q("1.94"), Q(10)
# Tenths. Each row gives the two kernel bounds at 5/4 and then at 3/2.
BOUNDS = {
    1: (168, 471, 174, 474),
    32: (161, 448, 165, 455),
    64: (154, 428, 160, 436),
    128: (144, 400, 151, 410),
    256: (131, 362, 139, 375),
    512: (112, 306, 122, 324),
}


def up(a, b):
    return -(-a//b)


def squared(k, K=K, terms=50):
    # sin(y)/y through degree 2*terms with the next Taylor term for the error.
    l = 2*terms+2
    assert 1 <= k <= N and N*N < K*K*(l+2)*(l+3)
    x, y = k*k, K*K
    num = den = 1
    for s in range(terms, 0, -1):
        den *= y*(2*s)*(2*s+1)
        num = den-x*num
    assert den == factorial(l-1)*K**(l-2)
    num = abs(num)*l*(l+1)*y+x**(terms+1)
    den *= l*(l+1)*y
    return min(SQ, up(K*K*SQ, k*k), up(num*num*SQ, den*den))


def envelope(K=K, terms=50, W=W, L=L):
    weights = [0]*(N+2)
    mass = moment = 0
    for k in range(N, 0, -1):
        z = squared(k, K, terms)
        weights[k] = max(weights[k+1], z)
        mass += up(z*100000, 314159*k)
        moment += up(z*100000*SCALE, 314159*isqrt(k*SCALE**2))
    assert Q(mass, SQ)+Q(K*K, 2*N*N)/PI < W
    assert Q(moment, SQ)+Q(2*K*K, 3*N*isqrt(N))/PI < L
    # Check the Horner calculation against direct rational sums.
    for k in (1, 191, 192, 593, 604, 1300, 4095, 4096):
        t = Q(k, K)
        v = sum((-1)**j*t**(2*j)/factorial(2*j+1) for j in range(terms+1))
        err = t**(2*terms+2)/factorial(2*terms+3)
        assert squared(k, K, terms) == -(-min(1, 1/t**2, (abs(v)+err)**2)*SQ//1)
    return weights


def tail(K=K, fees=(340, 860)):
    assert prod(PRIMES[:10]) > TOP and isqrt(N)**2 == N
    maxima = []
    for r in range(1, 10):
        total, euler = denominator(r, 6*N)
        one = prod(Q(p, p-1) for p in PRIMES[:r])
        mixed = prod(1+Q("1.415")/(p-1) for p in PRIMES[:r])
        mixed /= Q(isqrt(2**(r-1)*S*S), S)
        a = 16*isqrt(N)*euler/(3*PI)
        a += (Q("5.4")*root_upper(6)*min(mixed, one)+Q("4.83")*one)/PI
        maxima.append((a, total/PI))
    a, f = (max(v)*Q(K*K, N*N) for v in zip(*maxima))
    assert 2*a/3+3*f/2 < Q(fees[0], 1000) and 2*a+3*f/2 < Q(fees[1], 1000)
    assert Q("1.65")*(1+Q(7, 5)**2) < 5


def groups():
    result = {}
    for keep in (1, 3, 5, 15):
        ps = [p for p in PRIMES if p > 5 or keep % p == 0]
        assert len(ps) >= 9
        for r in range(1, 10):
            sel = ps[:r]
            if prod(sel) > TOP:
                break
            if keep % 5 == 0 and 5 not in sel:
                continue
            items = [(1, 0, 1)]
            for p in sel:
                for g, j, rad in items[:]:
                    h = g*p
                    while h <= N:
                        items.append((h, j+1, rad*p))
                        h *= p
            result[keep, r] = [
                (g, prod(p for p in (3, 5) if keep % p == 0 and g % p), max(0, r-j-1))
                for g, j, rad in items if prod(sel)*g//rad <= TOP
            ]
    return result


def build(exe, source="frequency_grid.c"):
    cc = os.environ.get("CC") or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    opts = []
    if not cc and os.name == "nt":
        # Fallback for a Windows installation with the project's bundled Clang.
        sysroot = Path.home()/".elan/toolchains/leanprover--lean4---v4.19.0"
        if (sysroot/"bin/clang.exe").is_file():
            cc = str(sysroot/"bin/clang.exe")
            opts = ["--sysroot="+str(sysroot), "-fuse-ld=lld", "-DNO_HEADERS"]
    if not cc:
        raise RuntimeError("Set CC to a C compiler supporting -O3 and -std=c11.")
    subprocess.run([cc, "-std=c11", "-O3", *opts, str(HERE/source),
                    "-o", str(exe)], check=True)


def compute(pairs, jobs, exe, weights=None):
    if weights is None:
        weights = envelope()
    encoded = {
        g: " ".join(str(up(weights[g*j]*100000, 2**11*314159*j))
                    for j in range(1, N//g+1)).encode("ascii")
        for g in {g for g, mask in pairs}
    }
    tasks = []
    for g, mask in pairs:
        r, n = D//4, 0
        while r < 8*D*N//g:
            r = up(r*(RATE+1), RATE)
            n += 1
        assert g*r >= 7*D*N
        parts = 1 if g > 40 else 2 if g > 10 else 4 if g > 2 else 16
        for i in range(parts):
            tasks.append((g, mask, i*n//parts, (i+1)*n//parts))

    def sample(task):
        g, mask, lo, hi = task
        args = [exe, *map(str, [g, RATE, STEP, mask, lo, hi])]
        values = list(map(int, subprocess.check_output(args, input=encoded[g]).split()))
        assert values[:4] == list(task) and len(values) == 4+11*4
        return (g, mask), values[4:]

    tasks.sort(key=lambda u: -(u[3]-u[2])*N//u[0])
    print("divisor and mask pairs, jobs, workers", len(pairs), len(tasks), jobs, flush=True)
    maxima = {key: [0]*44 for key in pairs}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for job in as_completed([pool.submit(sample, t) for t in tasks]):
            key, values = job.result()
            maxima[key] = list(map(max, maxima[key], values))
    return maxima


def combine(families, maxima, bounds=BOUNDS, fees=(340, 860)):
    for lower, targets in bounds.items():
        worst = [0]*4
        for group in families.values():
            totals = [0]*4
            for g, mask, index in group:
                h = g
                for p in (3, 5):
                    while h % p == 0:
                        h //= p
                if h == 1 and lower >= g:
                    index = max(index, (lower//g).bit_length()-1)
                assert 0 <= index <= 10
                bottom = isqrt(g*SQ*SQ)
                for j in range(4):
                    a = maxima[g, mask][index*4+j]
                    u = up(a*SQ*SQ, SCALE*bottom)
                    if j % 2:
                        u = max(u, up(500000*SQ*SQ, 7*314159*g*bottom))
                    totals[j] += u
            worst = list(map(max, worst, totals))
        caps = [up(x*1000, SQ)+fees[j % 2] for j, x in enumerate(worst)]
        print("P >=", lower, "bounds in thousandths", *caps)
        assert all(x <= 100*y for x, y in zip(caps, targets, strict=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=min(14, os.cpu_count() or 1))
    args = parser.parse_args()
    tail()
    families = groups()
    pairs = sorted({(g, m) for group in families.values() for g, m, index in group})
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/("frequency_grid.exe" if os.name == "nt" else "frequency_grid")
        build(exe)
        combine(families, compute(pairs, args.jobs, exe))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
