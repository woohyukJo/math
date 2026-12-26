"""Finite checks for BoundedRepresentatives and TargetPassage.

The short tests use direct first exits and exact integer digit sums.
For the large controlled jumps only the common leading digit and the
number of trailing zeros are stored. No asymptotic rank is estimated.
"""

from collections import Counter

from verify_phase_bridge import F, core, digits, pair_indices, switch, length


def rank_counts(b, k, tally):
    D = b - 1
    m = D // (D & -D)
    k1, k2 = k + 1, k

    def first(x, d, power):
        Q = b**power
        while x < Q:
            x += d + ds[x]
        return x - Q

    ds = bytearray(b**(k1+1))
    for x in range(1, len(ds)):
        ds[x] = ds[x // b] + x % b
    labels = {x: min(pow(2, i, m)*x % m for i in range(m)) for x in range(m)}

    def image(d, power, size, lab):
        return {first(x, d, power) for x in range(size) if labels[(x+d) % m] == lab}

    for d in range(2, 2*b+2):
        bound = b**(k2-1)
        if d+1+D*(k2-1) > bound or d-1+D*(k1+1) >= b**k2:
            continue
        for lab in set(labels.values()):
            upper = image(d+1, k2-1, d+1+D*(k2-1), lab)
            expanded = image(d, k2, bound, lab)
            assert len(expanded) <= len(upper)
            size = d-1+D*(k1+1)
            actual = image(d-1, k1, size, lab)
            last_child = image(d-1+D, k1-1, d-1+D*k1, lab)
            assert actual <= last_child
            assert all(labels[(x+d) % m] == lab for x in actual)
            restricted = {first(x, d, k2) for x in actual}
            longer = image(d-1, k1+1, size, lab)
            assert len(longer) <= len(restricted)
            if max(actual, default=0) < bound:
                assert restricted <= expanded
                if len(longer) == len(upper):
                    assert restricted == expanded
                    tally["filled ranks"] += 1
            tally["rank comparisons"] += 1


def residue_check(b, n, tally):
    D = b - 1
    goal = [0] + [D * (core(b, j) % 3 - 1) for j in range(1, n+1)]
    slots = [(0, 0)]
    for j in range(1, n+1):
        if j % b == 0:
            continue
        plus, minus = switch(b, j, n)
        diff = sum(digits(b, j*u)-digits(b, j*w) for u, w in slots)
        count, rem = divmod(goal[j]-diff, D)
        assert not rem
        slots.extend([(plus, minus) if count > 0 else (minus, plus)]*abs(count))
    l = length(b, max(n, max(max(t) for t in slots)))
    B = b**l
    Z = v0 = 0
    for u, w in slots:
        Z = Z*B**20 + u*B**10 + B**8 - 1 - B**2*w
        v0 += 8*l*D
    for j in range(1, n+1):
        total = digits(b, j*Z)
        for delta in range(D):
            d = 3*D+1-delta
            v = v0-delta
            assert total-v == goal[j]+delta
            assert (B*Z+v-d+1) % D == 0
            tally["translated residues"] += 1


def choices(b, A, cycle, m, tally):
    D = b - 1
    ell = len(cycle)
    K = ell+2
    d0 = 2*D+(2-A) % D
    d = D*10**13 + d0
    delta = (1-d) % D
    entries = []
    for ii, eta in enumerate(cycle, 1):
        for tau in (1, 3):
            for phase in cycle:
                w = (1-A-tau-phase) % m
                k = next(i for i in range(1, ell+1) if pow(2, i, m)*phase % m == eta)
                entries.append((ii*D*10**6, eta, tau, w, phase, k))
    q = 1
    while len(list(pair_indices(b, q, 3))) < len(entries):
        q += 1
    n = b**(q+1)-1
    slots = set(list(pair_indices(b, q, 3))[:len(entries)])
    r = [R+A+F(b, w)+digits(b, t) for R, _, t, w, _, _ in entries]
    unassigned = set(range(len(entries)))
    j = n
    E = D*(K*d//D)
    while j:
        assert min(r) >= 0
        f = [F(b, x) for x in r]
        rotation = pow(2, n-j+1, m)
        for i, (_, _, tau, _, phase, _) in enumerate(entries):
            u = tau-1-(n-j)
            assert (r[i]-d+1+rotation*phase+max(u,0)) % m == 0
            if u > 0:
                f[i] += d0+A+digits(b, u-1)
        if j in slots and unassigned:
            a = min(f[i] for i in unassigned)
            group = {i for i, x in enumerate(f) if x == a}
            assert group <= unassigned
            assert len({entries[i][1] for i in group}) == 1
            assert len({entries[i][4] for i in group}) == 1
            k = entries[min(group)][5]
            lam = k*d//D
            gamma = (a+delta) % D + 1
            assert (gamma-1-a) % D == delta
            assert max(f).bit_length() < lam
            r = []
            for value in f:
                z = value-a-1
                out = (D*lam+2*gamma-2+delta if z == -1
                       else F(b, z)+2*gamma+delta)
                # Directly evaluate the same two steps at a shorter carry.
                l = length(b, max(f)) + 2
                C = gamma*b**l
                short = F(b, C+z)+gamma-C+delta
                assert short + (D*(lam-l) if z == -1 else 0) == out
                r.append(out)
            unassigned -= group
            j -= 2
            tally["independent assignments"] += 1
        else:
            T = delta
            if j == b**q+1:
                T += q*E
            if core(b, j) == 1:
                T -= E
            r = [x+T for x in f]
            j -= 1
    assert not unassigned
    seen = set()
    for out, (_, eta, _, _, phase, k) in zip(r, entries):
        a, pos = K-k, -1-out
        assert pos > 0 and abs(pos-a*d) < d//100
        assert (pos+d-pow(2, n+1, m)*phase) % m == 0
        target = pow(2, n+1-K, m)*eta % m
        assert pow(2, -a, m)*(pos+d) % m == target
        seen.add(target)
        tally["phase matches"] += 1
    assert seen == set(cycle)
    tally["complete target lists"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for b in range(4, 15):
        residue_check(b, b+4, counts)
        if b <= 10:
            rank_counts(b, 3, counts)
        modulus = (b-1) // ((b-1) & -(b-1))
        pending = set(range(1, modulus))
        while pending:
            cycle = [min(pending)]
            while 2*cycle[-1] % modulus != cycle[0]:
                cycle.append(2*cycle[-1] % modulus)
            pending.difference_update(cycle)
            for A in (-1, 1, 2):
                choices(b, A, cycle, modulus, counts)
    print(dict(counts))
