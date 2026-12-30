"""LongPeriods and TemporalPrimitive. No radix, denominator or phase scan.

By default prove the scalar inequalities and the sufficiency of the two
price ceilings. Use --grid as well to certify the frequency estimates.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, isqrt
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify_phase_energy import (B, STAT, TOP, PI, S, build, ceil_cost,
                                 upper, root_up, weights, polys, tails,
                                 estimate, motions, log_bounds)
from verify_interval_band import launch, price
from verify_coherent_spectrum import phi
from verify_jump_spectrum import durations

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"rivers"))
from verify_middle_depth import fraction
from verify_spacing_bounds import short_bound

END = 16*B
ROOT = isqrt(B)
MAX_PI = Q("3.14160")
N = 120
THETA = Q(1, 2*N)+Q(7, 24*TOP)
NEAR = Q(".4")
QMIN, SIGMA = 278528, Q(".970")
SHIFT = Q(".0026")
DIRECT = 33


def limit(p):
    if p < DIRECT:
        return min(Q("33.9"), Q("34.2")-Q(".105")*p)
    return Q(35+p, 2)


def trig(i):
    """Lower and upper bounds on sin(pi*i/N) and cos(pi*i/N)."""
    x = Q(i, N)
    z = PI*min(x, 1-x)
    lo = sum((-1)**k*z**(2*k+1)/factorial(2*k+1) for k in range(12))
    c = sum((-1)**k*z**(2*k)/factorial(2*k) for k in range(12))
    err = Q(1, 10**10)+(MAX_PI-PI)/2
    assert z**24/factorial(24) < Q(1, 10**10)
    assert lo > 0 and lo < 1
    # The lower sine sum needs no angular allowance by monotonicity.
    s = Q(lo*10**10//1, 10**10)
    c *= 1 if 2*i <= N else -1
    return s, upper(lo+err, 10**10), -upper(-c+err, 10**10), upper(c+err, 10**10)


def oscillation():
    """The one-sided polynomial is >= -1/6, including near a jump."""
    a, b = Q("1.644"), Q(".815")
    assert PI**2/6-a-MAX_PI**2/(6*N*N) > 0
    assert b-MAX_PI**4/120-b*MAX_PI**2/(6*N*N) > 0
    z = Q(4, 5)*PI/N
    assert (N*(z-z**3/6))**2 > 6 and Q(4, 5*N) < Q(1, 6)
    second = fourth = Q(0)
    for i in range(1, N):
        t = Q(i, N)
        s, u, l, h = trig(i)
        low = t+PI*t*(1-t)*l/u if l >= 0 else t+MAX_PI*t*(1-t)*l/s
        high = t+MAX_PI*t*(1-t)*h/s if h >= 0 else t+PI*t*(1-t)*h/u
        assert 0 < low <= high
        second += t*t*low
        fourth += t**4*high
    assert 4*PI**2*second/(3*N) > Q(".885")
    assert 4*MAX_PI**4*fourth/(15*N) < Q(".569")
    poly = [Q(1, 6), -1, a, Q(".885"), -b-a*a/2, Q("-.569"), a*b, 0, -b*b/2]
    for start in (0, Q(2, 5)):
        width = Q(2, 5)
        coeff = [sum(v*comb(i, j)*start**(i-j)*width**j
                     for i, v in enumerate(poly) if i >= j) for j in range(9)]
        for k in range(9):
            assert sum(coeff[j]*Q(comb(k, j), comb(8, j)) for j in range(k+1)) > Q(".015")
    assert PI**2/12 > Q(".822")


def envelope(a):
    return [max(a[i:]) for i in range(len(a))]


def quadratic(a, passes):
    """Any positive test weights give a valid bound in CosetEnergy (1)."""
    w = a[:]
    for _ in range(passes):
        budget = sum(w)
        for j in range(3, N, 2):
            mass = j*sum(w[j-1::j])
            if mass > budget:
                for i in range(j-1, N-1, j):
                    w[i] *= budget/mass
        w = [upper(t, 10**9) for t in w]
    assert min(w) > 0
    charge = sum(t*t/v for t, v in zip(a, w, strict=True))
    return root_up(charge*max(j*sum(w[j-1::j]) for j in range(1, N, 2)))


@cache
def coefficients(factor):
    slope, amplitude, error, primitive = [], [], [], []
    for i, (_, ak, _, dk) in enumerate(weights(), 1):
        t = Q(i, N)
        a = Q(ak, STAT)
        d = 2*MAX_PI*i*Q(dk, STAT)
        keep = max(Q(0), a-factor*t*t*trig(i)[0])
        slope.append(2*keep)
        amplitude.append(keep/(PI*i))
        rem = root_up(d*d+min(a, factor*t*d)**2)/(PI*i)
        error.append(rem)
        primitive.append(rem/(2*PI*i))
    sl = envelope(slope)
    return (sum(envelope(amplitude)), sum(sl), root_up(sum(t*t/2 for t in sl)),
            quadratic(error, 4), sum(envelope(error)),
            quadratic(primitive, 0), sum(envelope(primitive)))


@cache
def tail_bounds():
    a, b, j, k = tails()
    # Include also the difference from 1/(vP) on the nonresonant side.
    for i, w in enumerate(polys()[1:], 1):
        t = Q("4.65")*i/TOP
        assert TOP-Q("4.65")*i > Q("2.7")*root_up(i)
        j += w*log_bounds(1+t)[1]/PI
        k += w*root_up(i//(i & -i))*t/(PI*TOP*(1+t))
    return a, b, j, k


@cache
def costs(p):
    h = p+1
    m, s, r, a, b, c, d = coefficients(3 if p < DIRECT else 6)
    delta = Q(2*h, B)
    gamma = Q(p, ROOT)
    amp = upper(m*gamma+Q("1.8")*delta, 10**5)
    slope = upper(s*gamma+250*delta, 10**4)
    rms = upper(r*gamma+250*delta, 10**4)
    u = upper(a*p+b*Q(2*h, ROOT))
    v = upper(c*p+d*Q(2*h, ROOT))
    if p >= 2:
        # At b>=B/2 with cofactor >=2 we may use E=sqrt(2b).
        # The deleted principal character saves one more unit.
        x = Q(p-1, ROOT)
        assert m*x+Q("3.6")*delta <= amp
        assert s*x+500*delta <= slope and r*x+500*delta <= rms
        assert a*(p-1)+b*Q(4*h, ROOT) <= u
        assert c*(p-1)+d*Q(4*h, ROOT) <= v
    d0, d1, j0, j1 = tail_bounds()
    assert amp < Q(".018") and slope < 1
    return amp, slope, rms, u, v, upper(d0+d1*h), upper(j0+j1*h)


def fast(p, factor):
    """PrimitiveReward (2) and the unmodified full mean."""
    low = B//factor
    def lw(a):
        return Q("1.5")+max(0, log_bounds(1/(PI*a))[1])

    h, x, y = Q(1, 350), Q(1, 1500), Q(1, 6000)
    u = x/3+lw(h)*lw(p*x)/(PI**2*ROOT)
    v = Q(low, low-1)*(1/h-1)*(2*y/3+lw(p*y)/(PI*ROOT))
    assert v < 1
    z = (Q(".5")+v/(3*(1-v)))*(Q(low, low-1)*(1/h-1))**2/(12*B)
    loss = 2*u+z/p
    e = loss+(10+log_bounds(Q(low))[1])/low
    adj = p+1-factor
    assert e < 1 and 1/(30*Q(ROOT, adj)**2) < Q(".01")
    orig = Q(2*(p+1), low)+Q(adj, ROOT)*(log_bounds(Q(ROOT, adj))[1]+Q("1.82"))/PI
    fee = h+z+Q(low, low-1)*loss+e/(1-e)
    assert orig+fee < Q(".05")
    return orig+fee

def setup():
    assert B == 2**23 and ROOT == 2896 and TOP == 680
    assert PI == Q("3.14159") and STAT == 2**19 and S == 10**6
    oscillation()
    fraction(QMIN, SIGMA)
    assert Q(17*20, 18) > log_bounds(Q(QMIN))[1]+4
    assert log_bounds(1+Q(END, 20))[1]+1+Q(1, 17) < 17
    assert log_bounds(2534)[0] > 4
    assert 60*27**2 < B//2-1
    assert max(short_bound(r) for r in range(22, 28)) == 543
    assert price(22, False, wide=True) == (QMIN//2, SIGMA, 428)
    assert launch(22, 3) == (163, 737, 1310)
    low = B//2
    counts = [launch(i, 3) for i in range(23, 27)]
    assert tuple(map(max, zip(*counts))) == (163, 1007, 1850)
    d = Q(".018")
    u, w = Q(".581")-2*d, Q(".582")+2*d
    lo, hi = u-log_bounds(1+u)[1], w-log_bounds(1+w)[0]
    assert Q(".081")-d+1-hi > Q(".92") and hi < Q(".137")
    growth = 1+(1-2*d)/w
    for k, s in [(3, Q(".098")), (6, Q(".0054"))]:
        assert (growth**k-1)*s > 1
        assert growth**(k-1)*(1+u)*s > 1+s-lo
    assert Q(".1034")+2*SHIFT < lo
    assert Q(".5")-d-2*SHIFT > Q(1, 3)
    assert (hi+2*SHIFT)*(1+2*d+2*SHIFT)/4 < Q(".066")
    assert Q(".031408")+d+SHIFT < Q(".053")
    loss = max(Q(163+1007+1850+52, B), Q(163+737+1310+52, low))
    assert Q(".0163")-d-SHIFT-loss > -Q(".005")
    # Both stages fit inside the domains used for the previous one.
    assert Q("3.07")+Q("1.5")+d < Q("4.65")
    assert Q("3.053")+Q(".003")+Q(3, low)+SHIFT < Q("3.07")
    assert (Q("3.553")+d+SHIFT)*low/(low-1) < Q("3.61")
    assert Q("3.61")*350/697 < Q("1.82")
    assert Q(1, DIRECT)+Q(22, low) < Q(".031")
    assert 18+7*Q("1.031") < 26
    rate = Q("1.82")*Q("1.031")/Q("2.75")
    assert Q("2.75")*isqrt(low) > 1400
    rx = rate/isqrt(low)+Q(52, low)
    assert 3*rx < Q(".003") and rx+Q(99, low) < Q(".001")
    assert Q("2.75")+4*rate*low/(low-1) < Q("5.5")
    assert 2+Q(low, low-1)*(4*52+99) < 310
    assert THETA-Q(1, 240)+Q(37, ROOT)+Q(260, low) < Q(".014")
    assert THETA+Q(37, ROOT)+Q(260, low) < Q(".018")
    assert Q("1.8")*3*2**25+238 < 2**28
    assert 680*2**28*11*300000 < 2**64
    assert 765*(2**28+1000) < 2**42 and 2**42*S < 2**64
    assert 1300*128*48*300000**2 < 2**63
    assert 3*2000000*270000**2 < 2**63
    assert 822*2000000*680*48 < 2**63


def entrance(p, factor):
    low = B//factor
    high = END if factor == 1 else B
    q = QMIN//factor
    d = costs(p)[0]
    K = limit(p)
    fee = fast(p, factor)
    r3, tau = (1007, 1850) if factor == 1 else (737, 1310)
    shift = SHIFT if p >= DIRECT else 0
    q0 = Q(".0163")-d-shift
    assert 0 < K <= 37
    tests = [(low, high, THETA-shift, K, 260)]
    if shift:
        r = -(-K//(Q(1, 2*p)-THETA-Q(240, low)))
        cut = min(high, (r*r+factor-1)//factor)
        assert cut >= low
        tests.append((low, cut, Q(1, 2*p), 0, 20))
        if cut < high:
            tests.append((cut, high, THETA, K, 260))
    best = Q(1)
    for left, right, alpha, beta, gamma in tests:
        assert alpha > 0
        for b in (left, right):
            eta = alpha+Q(beta, isqrt(factor*b))+Q("5.5")/isqrt(b)+Q(gamma+310, b)
            assert eta < Q(".020")
            w = 2*eta+Q(tau+543+100, b)
            gap = Q(".5")-fee+q0-eta-Q(163+r3+tau+120, b)
            for t in [Q(0), Q(".0036")]:
                n = max(Q(q), b*(w+t)/SIGMA)
                assert n/b < Q(1, 20)
                if factor == 2:
                    assert 17*n <= b and log_bounds(1+n)[1] < Q("12.92")
                best = min(best, gap+Q(52, 3)*t-n*log_bounds(1+n)[1]/b)
    assert isinstance(best, Q)
    return best


def scalar():
    setup()
    for factor in [1, 2]:
        margins = [(entrance(p, factor), p) for p in range(factor, 40)]
        margin, p = min(margins)
        print("Factor", factor, "minimum entrance slack in millionths",
              margin*S//1, "at", p, flush=True)
        assert margin > Q(".0008")
    print("Largest amplitude and slope errors",
          *(str(max(costs(p)[j] for p in range(1, 40))) for j in (0, 1)), flush=True)
    durations()
    print("Scalar, temporal and spatial estimates passed.", flush=True)


LINEAR = [(0, 0, Q(i, 2)) for i in range(17)]
SLATES = LINEAR + [(t, v, Q(k)) for t in range(2, 15, 2)
                   for v in (12, 24, 48) for k in (0, 1, 2)]
D = 64
SIZE = (465*D+99)//100


@cache
def penalties(x):
    return tuple(int(S*(k*x+phi(t, v, x))) for t, v, k in SLATES)


def curve(p, L, raw, *, bounds=None, step=D):
    _, _, _, u, v, dt, jt = costs(p) if bounds is None else bounds
    assert len(raw) == (465*step+99)//100
    table = []
    for i, (r, der, jumps, end) in enumerate(raw):
        a = Q(i, step)
        z = Q(i+1, step)*(1+Q(1, L*p))
        den = v/max(NEAR, a)**2
        edge = max(NEAR, a-Q(".5"))
        r += ceil_cost((dt+den)*z+u*max(0, 1-(a/NEAR)**2))
        table.append((der+ceil_cost(dt+den),
                      jumps+ceil_cost(dt+v*min(2/NEAR, 1/edge**2)),
                      end+ceil_cost(jt+2*v/max(NEAR, a)),
                      tuple(r-x for x in penalties(a))))
    return L, table


def score(p, tables, *, bounds=None, step=D, base=B):
    d, ds, eps = (costs(p) if bounds is None else bounds)[:3]
    reserve = Q(12, ROOT) if bounds is None else Q(0)
    prices = []
    for i in range(-307, 307, 5):
        l, r = Q(i, 100), Q(min(307, i+5), 100)
        if l > Q(".082")+d and r < Q(".92"):
            continue
        if Q(".5") < l < Q(".92") <= r:
            l = Q(".92")
        for mo in motions(l, r, d, ds, eps):
            choices = [estimate(t, mo, d, eps, base, reserve, 0, p, D=step, L=L,
                                slates=SLATES, linear=len(LINEAR), spatial=True)
                       for L, t in tables]
            prices.append(min(choices)[0])
    return max(prices)


def meshes(p):
    # The finer detuning grid is used only for the second multiplier.
    yield 32, D, 195
    if p in (4, 11, 12, 13):
        yield 48, 2*D, 265 if p == 4 else 230
    else:
        yield 32, D, 230


def grid(exe, jobs):
    payload = "\n".join(" ".join(map(str, row)) for row in weights()).encode("ascii")

    def part(task):
        L, step, a, b, scale = task
        out = subprocess.check_output([exe, *map(str, task)], input=payload)
        rows = [tuple(map(int, line.split())) for line in out.splitlines()]
        assert rows[0] == (a, b, L, step, 3000*scale)
        assert len(rows) == (465*step+99)//100+1
        assert all(len(row) == 4 and 0 <= min(row) <= max(row) < 2**32 for row in rows[1:])
        return rows[1:]

    def enqueue(p, L, step, scale):
        chunks = min(L, 3+(8+p-1)//p)
        tasks = []
        for j in range(chunks):
            a = p*L+j*L//chunks
            b = p*L+(j+1)*L//chunks
            tasks.append(pool.submit(part, (L, step, a, b, scale)))
        return L, step, tasks

    def collect(p, L, step, tasks):
        assert step % D == 0
        block = step//D
        parts = [task.result() for task in tasks]
        raw = []
        for i in range(SIZE):
            values = [row for rows in parts for row in rows[block*i:block*(i+1)]]
            raw.append(tuple(map(max, zip(*values, strict=True))))
        return curve(p, L, raw)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        scheduled = {p: [enqueue(p, *mesh) for mesh in meshes(p)] for p in range(1, 40)}
        results = []
        for p, tasks in scheduled.items():
            price = score(p, [collect(p, *item) for item in tasks])
            slack = int(limit(p)*S)-price
            print("P in", p, p+1, "charge", price, "slack", slack, flush=True)
            results.append((slack, p))
    assert len(results) == 39 and min(results)[0] > 0
    print("All 39 bounds passed. Smallest slack and band", min(results))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true")
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 10))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Choose at least one worker.")
    scalar()
    if args.grid:
        with TemporaryDirectory() as work:
            exe = Path(work)/("long.exe" if os.name == "nt" else "long")
            build(exe, "long_periods.c")
            grid(exe, args.jobs)


if __name__ == "__main__":
    main()
