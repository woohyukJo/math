"""Small integer counting tests for RowTuples (no asymptotic claims)."""
from collections import Counter
from itertools import product
from math import ceil, factorial, prod
from random import Random


def small_pairs(b, ell, t, rng, stats):
    n = b-t
    for _ in range(30):
        rows = []
        for _ in range(2):
            phase = rng.randrange(ell)
            high = b*rng.randrange(b*b)
            rows.append(Counter(((phase-high-x-1) % ell,
                                 (phase-b*(high+x)-y-1) % ell)
                                for x in range(t, b) for y in range(t, b)))
        totals, tv = [], []
        for r in rows:
            full = []
            for pos in range(2):
                c = Counter()
                for z, f in r.items():
                    c[z[pos]] += f
                full.append(c)
                assert max(c.values())*ell <= 3*n*n
            totals.append(full)
            tv.append(sum(abs(full[1][j]*ell-n*n) for j in range(ell)))
            assert tv[-1]*b*b <= 2*ell*n*n*(ell+2*t*b)
        agree = sum(totals[0][1][j]*totals[1][1][j] for j in range(ell))
        assert abs(agree*ell-n**4)*2*ell <= 3*tv[0]*n*n
        both = sum(v*rows[1][z] for z, v in rows[0].items())
        assert both*ell**2 <= 9*n**4
        stats["two digits"] += 1


def injections(b, ell, t, rng, stats):
    n = b-t
    for k in range(1, ell+1):
        dist = []
        for _ in range(k):
            phase = rng.randrange(ell)
            high = rng.randrange(b*b)
            dist.append(Counter((phase-b*high-x-1) % ell for x in range(t, b)))
        dp = {0: 1}
        for row in dist:
            new = Counter()
            for mask, v in dp.items():
                for j, count in row.items():
                    if not mask & (1 << j):
                        new[mask | (1 << j)] += v*count
            dp = new
        # Direct product with the actual digits for the short cases.
        if n**k <= 15000:
            brute = sum(prod(row[j] for j, row in zip(J, dist))
                        for J in product(range(ell), repeat=k)
                        if len(set(J)) == k)
            assert brute == sum(dp.values())
        padded = sum(dp.values())*factorial(ell-k)
        for _ in range(ell-k):
            new = Counter()
            for mask, v in dp.items():
                for j in range(ell):
                    if not mask & (1 << j):
                        new[mask | (1 << j)] += v
            dp = new
        assert dp.get((1 << ell)-1, 0) == padded
        stats["injection padding"] += 1


def fixed_rows(b, ell, t, rng, stats):
    for r in range(ell+1):
        used = set(rng.sample(range(ell), r))
        p = rng.randrange(ell)
        a = (ell-r)*ceil(b/ell)
        dp = Counter({(0, True): 1})
        o, c = 1, 0
        for i in range(8):
            new = Counter()
            for (v, free), count in dp.items():
                for d in range(b if free else t):
                    vp = (v*b+d) % ell
                    new[vp, (p-vp-1) % ell not in used] += count
            no = sum(v for (_, f), v in new.items() if f)
            nc = sum(new.values())-no
            assert no <= a*o+min(a, t)*c
            assert nc <= b*o+t*c
            if r == ell:
                assert no == 0 and nc == b*t**i
            dp, o, c = new, no, nc
            stats["fixed support"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen, tally = Random(109), Counter()
    for base, period, small in ((6, 4, 1), (8, 6, 2), (12, 9, 2),
                                (17, 8, 1), (20, 5, 4), (25, 11, 3)):
        small_pairs(base, period, small, gen, tally)
        injections(base, period, small, gen, tally)
        fixed_rows(base, period, small, gen, tally)
    print(dict(tally))
