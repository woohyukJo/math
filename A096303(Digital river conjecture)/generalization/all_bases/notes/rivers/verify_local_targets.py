"""Finite identities for LocalTargets and PhaseWords. Large powers stay symbolic."""
from collections import Counter
from itertools import product
from random import Random


def digits(x, b):
    assert x >= 0
    n = 0
    while x:
        x, z = divmod(x, b)
        n += z
    return n


def F(x, b):
    return x+digits(x, b)


def program(b, e, mode, stats):
    D = b-1
    m = D//(D & -D)
    if m == 1:
        return
    # Small label for which the full set of assignments can be enumerated.
    p = m//3 if m % 3 == 0 else 1
    cycle = [p]
    while 2*cycle[-1] % m != p:
        cycle.append(2*cycle[-1] % m)
    ell = len(cycle)
    d = 10**15*D+2
    delta = (1-d) % D
    A = 2-e
    K = ell+2
    spacing = 10**6*D
    entries = []
    for group, assignment in enumerate(product(cycle, repeat=min(ell, 2)), 1):
        for idx in range(7):
            R = group*10*spacing+(d-e) % D
            slot = idx % 2
            phi = cycle[slot]
            goal = assignment[slot]
            tau = 0
            if mode == "word":
                R += idx*spacing
                phi = cycle[0]
                u = (phi-e) % m
                x = R-1-u
            elif mode == "interval":
                u = (phi-e) % m+m*idx
                x = R-1-u
            else:
                tau = 1+idx % 3
                w = (1-A-tau-phi) % m+idx*m
                x = R+A+F(w, b)+digits(tau, b)
            entries.append([group, phi, tau, x, goal])
    q = 1
    while True:
        n = b**(q+1)-1
        pairs = []
        for j in range(n-5, b**q+1, -1):
            if j % b and (j-1) % b and (not pairs or j < pairs[-1]-1):
                pairs.append(j)
        if len(pairs) >= len(entries):
            break
        q += 1
    choices = []
    for _, phi, tau, _, goal in entries:
        choices.append(next(k for k in range(1, ell+1)
                            if pow(2, n+int(tau > 0)-k, m)*phi % m == goal))

    def ordinary(j, shift=0):
        for item in entries:
            group, phi, tau, x, _ = item
            left = tau-1-(n-j)
            correction = e+A+digits(left-1, b) if left > 0 else 0
            item[3] = F(x, b)+delta+shift+correction
            if j != 1:
                assert item[3] >= 0
            if left <= 0:
                assert (item[3]+delta+pow(2, n-j+1+int(tau > 0), m)*phi) % m == 0
            stats["regular updates"] += 1

    pts = set(range(len(entries)))
    j = n
    while j > b**q+1:
        if not pts or j not in pairs:
            ordinary(j)
            j -= 1
            continue
        values = [F(e0[3], b)+delta for e0 in entries]
        a = min(values)
        picked = {i for i, val in enumerate(values) if val == a}
        assert picked <= pts
        assert len({choices[i] for i in picked}) == 1
        assert len({entries[i][0] for i in picked}) == 1
        if mode == "word":
            assert len(picked) == 1
        k = choices[min(picked)]
        gamma = a % D+1
        lam = (K-k)*d//D
        for i, item in enumerate(entries):
            before = item[3]
            v = values[i]-a
            if v == 0:
                item[3] = D*lam+2*gamma-2+D*(a//D)+delta
                assert abs(item[3]-(K-k)*d) < d//10
            else:
                assert v.bit_length() < lam
                item[3] = F(v-1, b)+2*gamma+D*(a//D)+delta
                if i in pts:
                    assert abs(item[3]-before) < spacing//(8*n)
            stats["paired updates"] += 1
        pts -= picked
        j -= 2
    assert not pts
    extra = D*((K*d)//D)
    ordinary(b**q+1, q*extra)
    powers = {b**i for i in range(q+1)}
    for j in range(b**q, 0, -1):
        ordinary(j, -extra if j in powers else 0)
    for item, k in zip(entries, choices):
        z = -1-item[3]
        assert abs(z-k*d) < d//10
        assert (z+d-pow(2, k, m)*item[-1]) % m == 0
        stats[mode] += 1


def carry(gen, stats):
    for b in (4, 6, 7, 10, 16, 27, 101):
        D = b-1
        for _ in range(240):
            e = gen.randrange(16)
            d = e+gen.randrange(5, 200)
            delta = (1-d) % D
            Z, v = D*gen.randrange(1, 4), D*gen.randrange(1, 5)
            B = b**2
            W = B*Z
            L = (W+v-d-delta+1)//D
            if L < 10:
                continue
            # Compute s(x) in the complemented suffix without storing x.
            j = gen.randrange(1, 8)
            r = gen.randrange(B)
            s = d-e-1+D*L-digits(j*W+r, b)
            T = digits(j*Z, b)-v
            assert T % D == 0
            assert j*W+r-s-e == (j-1)*W+F(r, b)+T+delta
            if L < 150 and d < 65:
                X = ((b**(d-e)-1)//D)*b**L
                assert s == digits(X-1-j*W-r, b)
            stats["complement"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for base in (4, 6, 7, 10, 13, 16):
        for case in ("interval", "word", "hit"):
            program(base, 3, case, counts)
    carry(Random(187), counts)
    print(dict(counts))
