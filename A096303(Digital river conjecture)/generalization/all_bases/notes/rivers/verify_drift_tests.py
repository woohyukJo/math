"""Finite identities in SmallerDrifts and LeadGraph, without density assumptions."""

from collections import Counter
from itertools import combinations
from random import Random

from verify_exit_stream import digit_sum as s, first_exit


def graphs(ell, rng, counts):
    for _ in range(90):
        leads = [rng.randrange(1, 3*ell) for _ in range(ell)]
        edges = set()
        for i, j in combinations(range(ell), 2):
            jump = j-i-leads[j]+leads[i]
            direct = any((u+k) % ell == v for u, v in ((i, j), (j, i))
                         for k in range(1, 1+leads[v]-leads[u]))
            assert direct == (not 0 < jump < ell)
            if direct:
                edges.add((i, j))
                if jump in (0, ell):
                    counts["endpoint edges"] += 1
        largest = 1
        for mask in range(1, 1 << ell):
            sub = [j for j in range(ell) if mask >> j & 1]
            ind = not any(pair in edges for pair in combinations(sub, 2))
            f = [i-leads[i] for i in sub]
            ok = (all(x < y for x, y in zip(f, f[1:])) and f[-1]-f[0] < ell)
            assert ind == ok
            if ind:
                largest = max(largest, len(sub))
            counts["subsets"] += 1
        assert (largest == ell) == (len(set(leads)) == 1)
        assert largest <= len({(i-t) % ell for i, t in enumerate(leads)})
        assert largest <= max(sum(t <= v <= t+ell-2 for v in leads)
                              for t in leads)


def arrivals(b, rng, counts):
    D = b-1
    m = D
    while m % 2 == 0:
        m //= 2
    for _ in range(60):
        h = rng.randint(100, 120)
        P, H = b**h, D*h
        A = rng.randint(-D, D)
        d = (2-A) % D + 2*D
        inside = P-H-A
        phases = []
        values = []
        leads = sorted(rng.sample(range(1, 16), 2))
        for tau in leads:
            w = rng.randrange(2*D)
            X = P*P-tau*P-1-w
            y = H-1-A-w-s(w, b)-s(tau, b)
            for u in reversed(range(tau)):
                assert X < P*P
                X += s(X, b)+inside
                assert X == P*P-u*P+y
                if u:
                    y += s(y, b)-A-s(u-1, b)
            assert y >= 0
            chi = pow(2, tau, m)*(1-A-tau-w) % m
            assert (y+d) % m == chi
            phases.append(chi)
            values.append(y)
            counts["exit formulas"] += 1
        x, y = values
        k = leads[1]-leads[0]
        for _ in range(k):
            x += s(x, b)+d
        assert ((x-y) % m == 0) == ((pow(2, k, m)*phases[0]-phases[1]) % m == 0)
        counts["endpoint congruences"] += 1


def losses(b, counts):
    D = b-1
    lo, hi = 4, 9
    for a0 in range(1, b+1):
        Jmin = a0+D*lo
        bound = a0+D*(hi+1)
        tests = [a0+1+D*t for t in range(3)]
        while tests and b**((Jmin-tests[-1]+1)//D) < bound:
            tests.pop()
        if not tests:
            continue
        old = {}
        budget = 0
        failed = set()
        total = 0
        for l in range(lo, hi+1):
            J = a0+D*l
            S = {first_exit(b, a0, l, x) for x in range(J)}
            for d in tests:
                k = (J-d+1)//D
                current = {first_exit(b, d-1, k, x) for x in range(bound)}
                assert S <= current
                after = {first_exit(b, d, k, x) for x in S}
                drop = len(S)-len(after)
                if drop:
                    failed.add(J)
                total += drop
                nxt = {first_exit(b, d-1, k+1, x) for x in range(bound)}
                assert len(nxt) <= len(current)-drop
                if d not in old:
                    budget += len(current)
                else:
                    assert old[d] == current
                old[d] = nxt
                counts["drift cells"] += 1
        assert len(failed) <= total <= budget-sum(map(len, old.values()))
        counts["sum of losses"] += total


def prefixes(b, rng, counts):
    D = b-1
    for _ in range(100):
        h = rng.randrange(6, 25)
        P, H = b**h, D*h
        d0 = P-H-rng.randrange(31*D+1)
        u = 2*h+rng.choice((2, 3))
        a = rng.randint(1, P-H-40*D-1)
        k = (P+H+4*D-a+D-1)//D
        assert 1 <= d0-a <= D*(k-u) and a+D*k < b**u
        # A last nonzero digit is available even when the difference is a multiple of D.
        q, z = divmod(d0-a-1, D)
        assert q+1 <= k-u and q*D+z+1 == d0-a
        counts["prefix budgets"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(68)
    counts = Counter()
    for b in range(2, 18):
        arrivals(b, rng, counts)
        prefixes(b, rng, counts)
        if b <= 7:
            losses(b, counts)
        if b <= 10:
            graphs(b, rng, counts)
    print(dict(counts))
