"""FixedBaseWindows. Only integer inequalities decide the certificates."""
from collections import Counter
from fractions import Fraction
from math import exp, gcd, log
from verify_half_rows import U, bounds, ceildiv
from verify_zero_lead_rows import cycles, orbit_count


def weights(b):
    # The floating-point proposals can be replaced by any certified grid points.
    r = int(U*(1-log(b)/(0.95*b*b)))
    z = int(U*exp(-5.25/b))
    for c in (r, z):
        assert (U-bounds(c, b)[1])*bounds(c, 3*b//5)[0] >= U*(U-c)
        s = 95*b*b//100
        assert b*bounds(c, s)[1] < U

    def array(w):
        lo, hi = [U], [U]
        for _ in range(2*b+5):
            lo.append(w*lo[-1]//U)
            hi.append(ceildiv(w*hi[-1], U))
        return lo, hi

    return array(r), array(z)


def choices(b):
    (r, R), (z, Z) = weights(b)
    price = 285 if b < 640 else 300
    x0 = 4+ceildiv(price*b, 1000)
    p = 3*b//5
    cap = ceildiv(23*b, 40)-5

    def latest(k, q, x):
        # Initial height <= x M or a reset of height <= M + O(h).
        def both(t):
            return (r[q]*(r[x]-R[k]) > U*(U-r[t]) and
                    (k-1)*r[k+q-1] > U*(t+2))
        lo, hi = 0, b
        while lo+1 < hi:
            j = (lo+hi)//2
            if both(j):
                lo = j
            else:
                hi = j
        assert both(lo)
        return lo

    def moderate(k, q):
        assert 2*(k-1)*r[k+q-1] > U*(b+4)
        if 4*(k+6+1) < 3*(b-1)+16:
            return x0
        t = latest(k, q, x0)
        if t <= q:
            return x0
        # One whole spatial digit covers the reset.
        mass = (U-z[1])*U + Z[t-q]*(U-z[b-t])
        for y in range(1, x0):
            if mass < (U-Z[y])*U:
                return y
        return x0

    inner, outer = [], []
    for d in range(3, b//3):
        k = b-d
        x1 = moderate(k, 5)
        if x1 >= x0:
            continue
        j = min(29*b//100, latest(k, 2, x1)-p-3)
        if j < 1:
            continue
        assert r[4]*(r[k-6]-R[k]) > U*(U-r[5])
        K = min(cap, ((1000-price)*b-1)//1000 - d-11)
        if K > 0:
            inner.append((d, j, K))

    for d in range(3, b//4):
        k, q = b-d, d+3
        x1 = moderate(k, q)
        if x1 >= x0 or latest(k, d, x1) < p+d+2:
            continue
        for e in range(1, 8):
            if r[q-1]*(r[k-q+1-e]-R[k]) > U*(U-r[q-1]):
                break
        else:
            continue
        K = min(cap, ((1000-price)*b-1)//1000 - d-q+1-e-4)
        if K > 0:
            outer.append((d, e, K))

    return price, inner, outer


def phase_budget(b, u):
    """Vary the complemented prefix but fix its digit sum and units digit."""
    shifts = {(b-1)*j % u for j in range(u)}
    G = gcd(b-1, u)
    assert shifts == set(range(0, u, G))
    # The available extra ones exceed u, also for the largest outer digit.
    assert 4+(b-b//3)-b//4+(b-1) >= 5+u


def test(b, u, data):
    phase_budget(b, u)
    price, inner, outer = data
    G = gcd(u, b-1)
    distinct = ceildiv(u//G, ceildiv(6000+price*b, 1000*G))
    sizes = [100*(j+d)-2 for d, j, K in inner if distinct*K > u]
    low = Fraction(sum(sizes), 100*b*(b-1))
    gain, Kmin, tmax = 0, b, 0
    for i, (d, e, K) in enumerate(outer, 1):
        Kmin = min(Kmin, K)
        # A given duration cannot serve two digits, by the next hit time.
        tmax = max(tmax, (1000*(d+e+3)+price*b-1)//1000)
        per = ceildiv(tmax-1, u)
        gain = max(gain, Kmin*ceildiv(i, per))
    assert gain > 0
    return low, Fraction(u, gain), distinct, len(sizes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    stats = Counter()
    worst = (Fraction(1),)
    for b in range(128, 1024):
        cs = list(cycles(b))
        if not cs:
            stats["empty bases"] += 1
            continue
        stats["bases"] += 1
        stats["cycles"] += len(cs)
        data = choices(b)
        for u in sorted({len(c)//orbit_count(b, len(c)) for c in cs}):
            lo, hi, distinct, size = test(b, u, data)
            assert lo > hi, (b, u, lo, hi, distinct, size)
            worst = min(worst, (lo-hi, b, u, lo, hi))
            stats["orbit lengths"] += 1
            stats["phase improvement"] += int(distinct > 1)
    print(dict(stats))
    print("Least strict margin, base, orbit length and bounds", worst)
