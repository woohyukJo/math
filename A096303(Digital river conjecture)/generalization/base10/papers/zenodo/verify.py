"""Finite inputs of BaseTen.tex. Python 3.10+, standard library, assertions on.

Every test propagates a bound or a complete set of states. No test samples starts.
Usage: python -B verify.py [name ...]      (all tests by default, run in parallel)
"""
import sys
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Enable assertions")

UNITS = (1, 2, 4, 5, 7, 8)


def s(n):
    assert n >= 0
    a = 0
    while n:
        n, d = divmod(n, 10)
        a += d
    return a


def F(n):
    return n + s(n)


def best(N, m=9):
    """best[r][x] = max F(y), y<=x, y=r mod m (or -1). m=1 drops the residue."""
    out = []
    for r in range(m):
        row, top = [], -1
        for x in range(N):
            if x % m == r:
                top = max(top, F(x))
            row.append(top)
        out.append(row)
    return out


# ---------------------------------------------------------------- Section 2
def reverse():
    """Descending words, entries at most H at every clock."""
    G = best(20000, 1)[0]
    for c, H, V, N in ((0, 1000, 1839, 10**4), (-1, 1000, 1287, 10**3), (-1, 100, 224, 10**3),
                       (-2, 100, 148, 10**3), (1, 108, 1177, 10**4), (1, 10100, 13526, 10**4)):
        z = V
        for j in range(N-1, -1, -1):
            z = max(H, G[z]+c-s(j))
            assert z <= V, (c, H, V, j, z)
    z = 58                              # entries 23-s(j) at coefficient -2, repeated words
    for j in range(999, -1, -1):
        z = max(23-s(j), G[z]-2-s(j), 0)
        assert z <= 58
    assert max(map(s, range(59))) <= 14 and 58-4*(37-14-3) < 0
    # raising the coefficient: 27u+2c+2 <= 18j and 9v+c+2 < 10^(v-j)
    def boost(c, u, j, v):
        assert u < j <= v and 27*u+2*c+2 <= 18*j and 9*v+c+2 < 10**(v-j)
    boost(1, 4, 7, 9)
    u = 5
    for c, j, v in zip(range(2, 12), (8, 17, 31, 52, 84, 133, 207, 318, 485, 735),
                       (11, 20, 34, 55, 88, 137, 211, 322, 489, 740)):
        boost(c, u, j, v)
        u = v
    return "six reverse words, the return ceiling 58, coefficient 11 at exponent 740"


# ---------------------------------------------------------------- Section 3
def ascent():
    G = best(200, 1)[0]
    # returns to a boundary of order m, coefficient at least 2
    for m, cap, steps in ((2, 21, 3), (3, 58, 4)):
        z = 0
        for j in range(10**m-1, -1, -1):
            z = max(9*m-4-s(j), G[z]-2-s(j), 0)
            assert z <= cap
        z = cap
        for t in range(steps):
            assert z >= 0
            z = G[z]-9*m-1+s(t)
        assert z < 0
    for m, V, p in ((4, 148, 2), (12, 324, 3), (23, 1287, 3)):
        assert V < 2*10**p and V < 10**m and V+46 < 11*(9*m-9*p)
    # one hundred clocks above a boundary (m=0 is the origin)
    count = dips = 0
    for c in (2, 3):
        for m in (0, *range(2, 15)):
            for t0 in range({0: 3, 2: 4, 3: 5}.get(m, 12)):
                for z0 in range(100):
                    if (t0+1-z0-c) % 3 == 0 or (m == 0 and t0 == 2 and c == 2 and z0 < 10):
                        continue
                    count += 1
                    t, z = t0, z0
                    while z < 100:
                        assert t < 100
                        if z >= 0:
                            z = F(z)+c-s(t)
                        else:
                            dips += 1
                            assert m
                            z += 9*m-1-s(-1-z)+c-s(t)
                            assert z >= 100 if m == 14 else z >= 0
                        t += 1
                    assert t <= 100
    # any checkpoint x>=i inside one hundred at coefficient two
    for t0 in range(100):
        for z0 in range(t0, 100):
            if (t0-1-z0) % 3 == 0:
                continue
            t, z = t0, z0
            while z < 100:
                assert 0 <= z and t < 100
                z = F(z)+2-s(t)
                t += 1
            assert t <= 100
    return f"{count} local starts, {dips} repaired dips, checkpoints at coefficient two"


def lower(c, t, q, stop, z=0, last=10**5):
    """least possible height from >=z in phase q at clock t until stop(t,z)."""
    while not stop(t, z):
        assert t < last
        z += (t+1-c-q-z) % 9
        g = min(F(y) for y in range(z, F(z)+1, 9))
        z = g+c-s(t)
        assert z >= 0
        t, q = t+1, 2*q % 9
    return t, z


def fast():
    # speed ten: no phase
    clocks = []
    for t0 in range(1, 12):
        t, z = t0, 0
        while z < 10*t:
            z = min(F(y) for y in range(z, F(z)+1))+10-s(t)
            assert z >= 0
            t += 1
        clocks.append(t)
    assert clocks == [12, 22, 22, 32, 42, 52, 62, 132, 132, 132, 132]
    for t in range(100):
        for z in range(10*t, 1000):
            assert F(z)+10-s(t) >= 10*(t+1)
    # coefficient six over one hundred clocks
    for t0 in range(3):
        for q in UNITS:
            assert lower(6, t0, q, lambda t, z: z >= 1000)[0] <= 102
    # coefficient five from clock two
    hits = [lower(5, 2, q, lambda t, z: z >= 10**4)[0] for q in UNITS]
    assert hits == [1315, 1334, 1313, 1347, 1352, 1267]
    for t0 in (0, 1):
        for q in UNITS:       # the first steps stay nonnegative
            lower(5, t0, q, lambda t, z: t == 2)
    # constant reverse ceilings at coefficient -12
    for lo, hi, V, S in ((2, 3, 32, 11), (4, 6, 62, 14), (7, 12, 108, 18), (13, 23, 214, 19),
                         (24, 45, 408, 21), (46, 79, 714, 24), (80, 149, 1344, 27)):
        assert all(F(x)-12 <= V and s(x) <= S for x in range(V+1))
        assert 9*hi <= V < 10**lo and V+2*S+1 < 2*(9*lo+10)
    return "coefficients five, six and ten, seven ceilings"


def restart():
    up = [lower(3, t, q, lambda t, z: z >= 100*((t+99)//100))[0] for t in (100, 101) for q in UNITS]
    assert up == [146, 155, 156, 143, 139, 255, 143, 146, 155, 139, 255, 339]
    G = best(100, 1)[0]
    assert G[21]-18-19 < 0
    dips = 0
    for m in range(3, 14):
        for e in (0, 1):
            for t0 in range(12):
                for z0 in range(100):
                    if (t0-1-z0) % 3 == 0:
                        continue
                    t, z = t0, z0
                    while z < 100:
                        assert t < 100
                        if z >= 0:
                            z = F(z)+2-s(t)
                        else:
                            dips += 1
                            z += 9*(m+2)+1+e-s(-1-z)-s(t+e)
                            assert z >= 0 and (m < 13 or z >= 100)
                        t += 1
                    assert t <= 100
    return f"twelve delayed starts, {dips} repaired dips"


# ---------------------------------------------------------------- Section 4
R = Q(7, 8)
LAM = sum(R**d for d in range(10))
GOAL, STEP = 2108000, 10004


def cells():
    """Least charge for crossing a good cell of width 10^4, in 1/5000 of a unit."""
    W, BIN = 10**4, 24
    G = best(W)
    half = {v: (5000*R**(5-v)).__floor__() for v in range(-60, 52)}
    assert half[51] >= GOAL
    bins = W//BIN+1
    cand = [GOAL]*(bins+1)
    dig = [s(t) for t in range(100)]

    def run(z, t, b, q, p, limit):
        """round to the phase, follow the greatest output through clock 100"""
        while t < 100:
            z -= (z-(t+1-b-q)) % 9
            if z < 0:
                return None
            v = b-dig[t]
            if v >= 51:
                return GOAL, 0
            y = G[z % 9][z]+v
            if y >= W:
                return p+half[v], None
            if y < 0:
                return None
            p += 2*half[v]
            if p >= limit:
                return None
            z, t, q = y, t+1, 2*q % 9
        return p, z

    least = GOAL*10

    def record(res):
        nonlocal least
        if res is None:
            return
        p, z = res
        if z is None:
            least = min(least, p)
        elif p < cand[z//BIN]:
            cand[z//BIN] = p
    for t in range(100):
        for b in range(-35, 69):
            v = b-dig[t]
            if v >= 51 or 72+v < 0:
                continue
            for q in UNITS:
                record(run(72+v, t+1, b, q, half[v], GOAL))
    for v in range(-72, -35):      # b <= -36: the height cannot increase in this hundred
        record(((5000*R**(5-v)).__floor__(), 72+v))
    cost = 0
    for j in range(bins):
        now = min(cand[j:])
        assert now >= cost
        cost = now
        if cost >= GOAL:
            break
        if cost == min(cand[j+1:]):
            continue
        z = min(BIN*(j+1), W)-1
        for b in range(-35, 69):
            for q in UNITS:
                record(run(z, 0, b, q, cost, GOAL))
    assert least >= GOAL, least
    return f"no crossing of a good cell is charged less than {GOAL}"


def prefix(N):
    a = [Q(0)]
    for t in range(N):
        a.append(a[-1]+R**s(t))
    return a


def weights():
    # bad cells: residue below 1+(9l-39)/10^4 modulo 10^l, some l>=5
    bad = sum((1+Q(l, 1000))*LAM**-l for l in range(5, 60))+Q(1, 10**30)
    assert bad+LAM**-12 < Q(2, 1000) and bad < Q(1, 1000)
    assert GOAL*(Q(999, 1000)-LAM**-2) > STEP*R**3*LAM**3*(1+R/LAM**2)
    return "good cells and the delay at coefficient two"


THREE = ((1000, 2000, 1237), (2000, 10000, 3431), (10000, 100000, 20179))
FOUR = ((20, 30, 22), (27, 100, 0), (100, 200, 161), (180, 1000, 0), (400, 1220, 1212), (408, 1300, 0),
        (700, 1700, 1626), (730, 2000, 0), (1000, 3000, 2122), (1100, 4000, 3143), (1200, 5000, 4143),
        (1300, 6000, 5143), (1400, 7000, 6143), (1500, 8000, 7143), (1600, 9000, 8143), (1700, 10000, 9143),
        (2001, 10120, 10116), (2009, 10200, 0), (2015, 10210, 10207), (2020, 10220, 10213), (2028, 10300, 0),
        (2063, 10340, 10336), (2070, 10350, 10344), (2090, 10380, 10372), (2092, 10400, 0), (2100, 11000, 10402),
        (2190, 11100, 11093), (2220, 11130, 11123), (2240, 11160, 11152), (2244, 11200, 0), (2300, 11300, 11230),
        (2500, 11600, 11526), (2540, 12000, 0), (3000, 13000, 12237), (3700, 20000, 0), (4010, 20120, 20113),
        (4030, 20150, 20142), (4035, 20200, 0), (4100, 20300, 20239), (4120, 20330, 20322), (4127, 20400, 0),
        (4200, 20500, 20461), (4250, 21000, 0), (5000, 22000, 21433), (5900, 23000, 22932), (6200, 23300, 23235),
        (6400, 23600, 23526), (6440, 24000, 0), (7000, 25000, 24300), (9000, 28000, 27267), (9200, 30000, 0),
        (10000, 100000, 30219))
FIVE = ((100, 20, 13), (108, 100, 0), (200, 200, 175), (290, 300, 293), (320, 330, 323), (327, 400, 0),
        (400, 500, 450), (450, 1000, 0), (602, 1080, 1074), (604, 1100, 0), (1000, 2000, 1303), (1800, 10000, 0),
        (2000, 10100, 10050), (2090, 10200, 10193), (2120, 10230, 10223), (2127, 10300, 0), (2200, 10400, 10350),
        (2260, 11000, 0), (3000, 12000, 11423), (5100, 14200, 14130), (5180, 15000, 0), (6000, 16000, 15685),
        (6400, 20000, 0), (6404, 20001, 20001))


def routes():
    M = prefix(30300)
    for c, start, rows, count in ((3, 0, THREE, 0), (4, 0, FOUR, 15), (5, 61, FIVE, 9)):
        X, T, slides = start, 0, 0
        rate = Q(2108*998, STEP)*R**(c-5)/LAM**3
        for Y, U, Z in rows:
            assert X < Y <= 10**4 and U <= 10**5
            if Z:
                assert T <= Z
                assert M[Z]-M[T]+LAM**-12 < rate*(M[Y]-M[X])
                if U > Z:
                    assert s(Z)+2 >= s(Y)+c
                    assert all(s(v)+1 >= s(Y)+c for v in range(Z+1, U))
            else:
                V = T//10
                slides += 1
                assert c > 3 and U == 10*(V+Y-X)
                assert all(s(V+j) == s(X+j)+1 for j in range(Y-X))
            X, T = Y, U
        assert slides == count
    return "routes of 3, 52 and 24 steps"


# ---------------------------------------------------------------- upper words
def word(c, phase, entry, limit, cap=lambda i, z: z, first=0, N=10**4, table=[None]):
    """Greatest height over clocks first..N, entries <= entry at every clock.
    phase(i) is the required residue of x at clock i. Returns the peak after a
    step and the output of the last step."""
    if table[0] is None:
        table[0] = best(20000)
    G = table[0]
    z, peak = -1, 0
    for i in range(first, N):
        b = cap(i, max(entry, z))
        assert b < limit
        r = phase(i) % 9
        z = G[r][b]+c-s(i) if b >= 0 and G[r][b] >= 0 else -1
        peak = max(peak, z)
    return peak, z


def upper():
    out = []
    for q in UNITS:
        p, e = word(1, lambda i, q=q: i-q*pow(2, i, 9), 240, 20000)
        assert p <= 1322 and e <= 232
        p2, e2 = word(2, lambda i, q=q: i-1-q*pow(2, i, 9), 240, 20000)
        assert p2 <= 19999 and e2 <= 10**4
        p3, e3 = word(2, lambda i, q=q: i-1-q*pow(2, i, 9), 240, 20000, cap=lambda i, z: min(z, i-2))
        assert e3 <= 240
        out.append((p, e, p2, e2, e3))
    sign = lambda i, p: p if i % 2 == 0 else -p
    a = word(0, lambda i: i+1+sign(i, 3), 240, 20000)
    b = word(-1, lambda i: i+2+sign(i, 6), 240, 20000)
    d = word(1, lambda i: i+sign(i, 3), 240, 20000, cap=lambda i, z: min(z, i-1) if i % 10 == 2 else z)
    for p, e in (a, b, d):
        assert p <= 1322 and e <= 232
    return "units (peak,end,peak,end,lag end) max " + str(tuple(max(t) for t in zip(*out))) + f"; phases 3,6: {a} {b} {d}"


# ---------------------------------------------------------------- Section 6
MARKS = {(672, 0): 326, (742, 3): 299, (744, 10): 297, (746, 16): 294, (747, 3): 295, (762, 6): 292}


def terminal():
    seen, starts = set(), 0
    for v in range(-325, 45):
        if (v+1) % 3 == 0:
            continue
        starts += 1
        for j in range(10**4):
            v += 2-s(j)+(s(v) if v >= 0 else 35-s(-1-v))
            assert -10**4 < v
            if v >= 10**4:
                seen.add((10**4-j-1, v-10**4))
                break
        else:
            raise AssertionError
    assert starts == 246 and seen == set(MARKS)
    ends, rows = set(), []
    for (t, w), k in MARKS.items():
        z, m, ref, row = 206-3-w-s(w)-s(t), t-1, 0, []
        while ref < 3:
            if z >= 0:
                z += s(z)+(1, 3, 7)[ref]-2-s(m-1)
            else:
                row.append((m, z))
                z += (160, 68, 378)[ref]+(1, 3, 7)[ref]-3-s(-1-z)-s(m-1)
                ref += 1
            m -= 1
        assert z >= 0
        row.append((m, z))
        u, i = m, 0
        while m:
            z += s(z)+s(9*i)-4-s(m-1)
            assert 0 <= z < 10**5
            i, m = i+1, m-1
        for _ in range(k):
            z += s(z)+s(9*i)-47
            assert 0 <= z < 10**5
            i += 3
        assert u % 3 == 683 % 3 and k == 292+(683-u)//3 and i <= 2000
        ends.add((i, z))
        rows.append(((t, w), row, k))
    assert ends == {(1559, 8893)}
    assert [r[1] for r in rows] == [
        [(641, -4), (588, -16), (582, -8), (581, 353)], [(692, -7), (675, -1), (663, -8), (662, 353)],
        [(694, -5), (679, -3), (669, -5), (668, 353)], [(713, -1), (686, -17), (678, -14), (677, 344)],
        [(697, -13), (679, -15), (675, -2), (674, 362)], [(738, -5), (689, -6), (684, -2), (683, 362)]]
    return "246 starts reach six marks, one common state"


# ---------------------------------------------------------------- Section 8
def ready(c, p, i, x):
    return x+c >= i+1 and (i % 10 <= 2 if c == 0 else p == 3 or i <= 2 or i >= 8)


def pairs():
    G = best(2000)
    G1 = best(2000, 1)[0]
    modes = ((0, 6), (1, 3), (1, 6))
    sign = lambda i, p: p if i % 2 == 0 else -p
    # deficits before the boundary, with phase. The clock is C-1-j, j=100a+t.
    for H, cap in ((18, 36), (27, 90), (117, 180)):
        for c, p in modes:
            for a in range(9):
                r = cap
                for t in range(99, -1, -1):
                    res = (t+a+c-1-sign(t+1, p)) % 9      # input at C-1-j
                    r = max(H-2-c-a-s(t), G[res][r]-c-a-s(t), 0)
                    assert r <= cap
    for H, cap, n in ((18, 36, 5), (27, 90, 10), (36, 180, 10), (126, 1839, 19)):
        r = cap
        for t in range(n):
            if r >= 0:
                r = G1[r]+1-H+s(t)
        assert r < 0
    count = 0
    for c, p in modes:
        for m in (0, *range(2, 15)):
            for t0 in range(100 if m == 0 else 11 if m < 14 else 22):
                for z0 in range(100):
                    if (z0-t0+c-1-sign(t0, p)) % 9 or (m == 0 and not ready(c, p, t0, z0)):
                        continue
                    count += 1
                    t, z = t0, z0
                    while z < 100:
                        assert t < 100
                        if z >= 0:
                            z = F(z)+c-s(t)
                        else:
                            assert m
                            z += 9*m-1-s(-1-z)+c-s(t)
                            assert z >= 100 if m == 14 else z >= 0
                        t += 1
                    assert t <= 100
    return f"{count} local starts, three deficit ceilings"


def gap():
    """The second seed: a gap of 6500 below 10^6 at every power."""
    sign = lambda i, p: p if i % 2 == 0 else -p
    p, e = word(1, lambda i: i+sign(i, 3), 54, 20000, first=120)
    assert p <= 1330 and e <= 240
    N = 1002000
    top, G = [-1]*9, []
    for x in range(990000, N):
        r = x % 9
        top[r] = max(top[r], F(x))
        G.append(tuple(top))
    z = 1001330
    for u in range(999, -1, -1):        # clock 10^(m+1)-1-u, odd exactly when u is even
        r = (-u+(3 if u % 2 else -3)) % 9  # the clock is -u modulo 9
        z = G[z-990000][r]+1-63+s(u)
        assert 990100 <= z < N
    assert z <= 992911
    return f"delayed word {p, e}, final value {z}"


def seed():
    state = set(range(-4998, 13525, 9))
    assert len(state) == 2059
    log = {}
    for t in range(10950, 6849, -1):
        if t in (10950, 10900, 10000, 8500, 6850):
            log[t] = (len(state), min(state), max(state))
        assert all((y-t+3)*(1 if t % 2 == 0 else -1) % 9 == 3 for y in state)
        state = {y+s(y)+1-s(t-1) if y >= 0 else y+9999-s(-1-y)-s(t-1) for y in state}
    assert state == {9993}
    assert log == {10950: (2059, -4998, 13524), 10900: (199, 64, 13528), 10000: (11, 1135, 14500),
                   8500: (3, 4000, 10003), 6850: (2, 9991, 10009)}
    return "2059 states reach 9993 at clock 6849"


TESTS = (reverse, ascent, fast, restart, cells, weights, routes, upper, terminal, pairs, gap, seed)


def main():
    names = sys.argv[1:] or [f.__name__ for f in TESTS]
    if len(names) == 1:
        print(f"{names[0]}: {globals()[names[0]]()}")
        return
    from subprocess import run
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(4) as pool:
        res = list(pool.map(lambda n: run([sys.executable, "-B", __file__, n], capture_output=True, text=True), names))
    bad = 0
    for n, r in zip(names, res):
        print(r.stdout.strip() if r.returncode == 0 else f"{n}: FAILED\n{r.stderr[-1500:]}")
        bad += r.returncode != 0
    raise SystemExit(bad)


if __name__ == "__main__":
    main()
