"""Arithmetic of simultaneous phase programs, with very large carries symbolic."""
from collections import Counter

from verify_phase_bridge import F, core, digits, pair_indices


def schedule(b, shift, counts):
    D, m = b-1, b-1
    while m % 2 == 0:
        m //= 2
    if m < 3:
        return
    # Repeated coefficients intentionally use different experiments.
    coeff = (1+shift, 1+shift, shift, 2+shift)
    s0 = 4*D+(max(coeff)-1) % D
    table = []
    for i, A in enumerate(coeff):
        phase = 1
        while True:
            for tau in (1, 2, 5):
                w = (1-A-tau-phase) % m
                k = 1+(phase+i*tau) % m
                table.append((i, A, tau, w, phase, k))
            phase = 2*phase % m
            if phase == 1:
                break
    q = 1
    while len(list(pair_indices(b, q, 6))) < len(table):
        q += 1
    pairs = set(list(pair_indices(b, q, 6))[:len(table)])
    n, K = b**(q+1)-1, m
    gap = 1
    while b**gap <= 2*(n+K+1):
        gap += 1
    l = [(i+1)*gap for i in range(len(coeff))]
    r = l[-1]+15
    d = b**r
    B = [D+A-max(coeff) for A in coeff]
    power = [b**(r-a) for a in l]
    ds = [P-D*(r-a)-x for P, a, x in zip(power, l, B)]
    t = [d-y for y in ds]
    for i, A in enumerate(coeff):
        assert (ds[i]-s0+A-2) % D == 0 and ds[i] > s0
    E = (4*n+4*K+10)*d
    E += (-E) % D
    tr = [0]*(n+1)
    tr[b**q+1] = q*E
    for i in range(q+1):
        tr[b**i] = -E
    R = s0+10*D
    x = [R-(i-2)*D+A+F(b, w)+digits(b, tau) for i, A, tau, w, phase, k in table]
    remaining = set(range(len(x)))
    j = n
    while j:
        assert min(x) >= 0
        u = [tau-1-(n-j) for i, A, tau, w, phase, k in table]
        for y, left, (i, A, tau, w, phase, k) in zip(x, u, table):
            assert (y+t[i]+max(0, left)+pow(2, n-j+1, m)*phase) % m == 0
            counts["residual phases"] += 1
        a = [F(b, y)+t[i] for y, (i, *_) in zip(x, table)]
        if j in pairs and remaining:
            assert max(u) <= 0
            a0 = min(a[h] for h in remaining)
            assert all(a[h] > a0 for h in range(len(x)) if h not in remaining)
            group = {h for h in remaining if a[h] == a0}
            members = {(table[h][0], table[h][2], table[h][4], table[h][5]) for h in group}
            assert len(members) == 1
            i, tau, phase, k = members.pop()
            gain = E-n*d+(n-tau+1-k)*ds[i]
            lam, gamma = gain//D, a0 % D+1
            assert gain > 2*n*d
            # Store T_j and T_{j-1} as (multiplier of b^lam, low part).
            tr[j] = (gamma, -1-a0)
            tr[j-1] = (-gamma, gamma+D*(a0//D))
            new = []
            for h, value in enumerate(a):
                z = value-a0-1
                assert -1 <= z < b**(r+10) and lam > r+10
                y = D*lam+2*gamma-2 if z == -1 else F(b, z)+2*gamma
                new.append(y+D*(a0//D)+t[table[h][0]])
                counts["symbolic assignments"] += 1
            x = new
            remaining -= group
            j -= 2
        else:
            for h, (i, A, tau, w, phase, k) in enumerate(table):
                extra = ds[i]-s0+A+digits(b, u[h]-1) if u[h] >= 1 else 0
                x[h] = a[h]+tr[j]+extra
            j -= 1
    assert not remaining
    for j in range(1, n+1):
        assert tr[j] == tr[core(b, j)]
        a = tr[j]
        assert (sum(a) if isinstance(a, tuple) else a) % D == 0
        counts["repetition constraints"] += 1
    for y, (i, A, tau, w, phase, k) in zip(x, table):
        z = -1-y
        assert abs(z-k*power[i]) <= 200*n*D*r
        assert (z+ds[i]) % m == pow(2, n+1, m)*phase % m
        assert 0 < z < d*(K+1)
        counts["row arrivals"] += 1


def slots(b, counts):
    for gamma in range(1, b):
        for lam in range(3, 8):
            pivot = gamma*b**lam
            assert F(b, pivot-1)+gamma-pivot == (b-1)*lam+2*gamma-2
            for z in (0, b, b+1, b**lam-1):
                assert F(b, pivot+z)+gamma-pivot == F(b, z)+2*gamma
                counts["direct slots"] += 1
    D = b-1
    for U in (1, b+1, b**3-1):
        s0 = digits(b, U)
        for lam in (4, 17):
            X = U*b**lam
            for v in (0, 1, b-1, b**lam-1):
                y = X-1-v
                assert digits(b, y) == s0-1+D*lam-digits(b, v)
                for d0 in (8, 41):
                    for off in (d0, 0, -1):
                        assert X-1-(F(b, y)+off) == F(b, v)-(D*lam+s0+d0-1)+d0-off
                        counts["inner drift"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    for base in (12, 13, 15, 18, 22, 25):
        slots(base, stats)
        for delta in (-2, 0):
            schedule(base, delta, stats)
    print(dict(stats))
