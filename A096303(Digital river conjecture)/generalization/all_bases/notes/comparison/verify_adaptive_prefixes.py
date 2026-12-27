"""Finite tests for IntervalSplits and AdaptivePrefixes.

The short trees use rational trial subdivisions, not Brouwer iteration.
Raw child masses are rounded from the distribution at one eligible leaf.
We test the inequalities with slack and check the resulting code exactly.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import ceil, exp, log
from random import Random


def probability(b, z):
    vals = [exp(-i*z) for i in range(b)]
    rho = log(sum(vals))
    return [v/sum(vals) for v in vals], rho, rho+z


def beta(l, t, K=4):
    return min(log(l/log(l)), max(0, exp(-t/(K*l))-1))


def arg(t0, x, y):
    return t0+len(y)-sum(y)-len(x)+sum(x)


def overlap(ab, cd):
    return max(ab[0], cd[0]) < min(ab[1], cd[1])


def length(ab):
    return ab[1]-ab[0]


def mid(ab):
    return (ab[0]+ab[1])/2


def inside(x, ab):
    return ab[0] <= x < ab[1]


def tree(b, l, t0, stats, perturb=None):
    D = b-1
    unit = (Fraction(0), Fraction(1))
    X, Y = {(): unit}, {(): unit}
    assigned = {}
    intervals = [{(): unit}, {(): unit}]

    def available(x):
        return all(x[:i] not in assigned for i in range(len(x)+1))

    def reserve(y):
        J = Y[y]
        pairs = [(x, I) for x, I in X.items() if available(x)
                 and (overlap(I, J) if len(x) < l else inside(mid(I), J))]
        if not pairs:
            return
        pairs.sort(key=lambda pair: pair[1])
        assert sum(length(I) for x, I in pairs) <= 9*length(J)
        group = 0
        indices = Counter()
        for x, I in pairs:
            assert length(I) <= 4*length(J) and overlap(I, J)
            z = beta(l, arg(t0, x, y))
            group = max(group, ceil(z))
            code = (0,)*group+(1,)+(0,)*indices[group]+(1,)
            indices[group] += 1
            assigned[x] = y+code
            stats["reserved"] += 1

    def try_small():
        for x, I in X.items():
            if len(x) != l or not available(x):
                continue
            y, J = next((y, J) for y, J in Y.items() if inside(mid(I), J))
            if 4*length(J) <= length(I):
                assert I[0] < J[0] and J[1] < I[1]
                assigned[x] = y
                stats["small"] += 1

    def boundary(side, A, eligible):
        for (x, I), (y, J) in combinations(eligible, 2):
            assert overlap(I, A) and overlap(J, A)
            j = next(i for i, (v, w) in enumerate(zip(x, y)) if v != w)
            assert (x[j] > y[j]) == (side == 0)
            sums = [Fraction(0), Fraction(0)]
            left = mid((max(A[0], I[0]), min(A[1], I[1])))
            right = mid((max(A[0], J[0]), min(A[1], J[1])))
            for u in (x, y):
                zside = int((u == y) == (side == 0))
                for t in range(j+1, len(u)):
                    if (u[t] == 0) != bool(zside):
                        continue
                    sibling = intervals[1-side][u[:t]+(zside,)]
                    assert left < sibling[0] and sibling[1] < right
                    assert length(intervals[1-side][u[:t]]) >= length(A)
                    sums[zside] += length(sibling)
                    stats["zero neighbor" if zside else "nonzero neighbor"] += 1
            assert max(sums) <= length(A)

    while True:
        candidates = [(length(I), -side, x) for side, P in enumerate((X, Y))
                      for x, I in P.items() if len(x) < l]
        if not candidates:
            break
        S, neg, x = max(candidates)
        side = -neg
        P, Q = (X, Y) if side == 0 else (Y, X)
        A = P[x]
        eligible = sorted(((y, I) for y, I in Q.items()
                           if length(I) <= 4*S and overlap(I, A)), key=lambda z: z[1])
        boundary(side, A, eligible)
        if side == 1 and len(x) == l-1:
            reserve(x)
        del P[x]
        digits = list(range(b)) if not side else list(reversed(range(b)))
        selected = [beta(l, arg(t0, x, y) if not side else arg(t0, y, x))
                    for y, _ in eligible]
        probs, _, _ = probability(b, selected[0] if selected else 0)
        units = [round(10**7*m) for m in probs]
        if perturb:
            units = [u*perturb.randint(1, 10) for u in units]
        cursor = A[0]
        for d in digits:
            f = Fraction(units[d], sum(units))
            child = (cursor, cursor+S*f)
            cursor = child[1]
            assert f > 0
            for z, (_, I) in zip(selected, eligible):
                if not overlap(I, child):
                    continue
                pi, rho, tau = probability(b, z)
                cost = rho+d*z
                assert abs(log(pi[d])+cost) < 1.e-11
                assert abs(log(float(f))+cost) <= 50*tau/l
                stats["conditional cost"] += 1
            P[x+(d,)] = intervals[side][x+(d,)] = child
        assert cursor == A[1]
        try_small()
    all_inputs = list(product(range(b), repeat=l))
    for x in all_inputs:
        assert sum(x[:j] in assigned for j in range(1, l+1)) == 1
        stats["covered"] += 1
    codes = [assigned[w] for w in sorted(assigned)]
    for first, second in zip(codes, codes[1:]):
        assert first > second and first[:len(second)] != second
        stats["reversed"] += 1
    assert all(w and v and max(len(w), len(v)) >= l-1 for w, v in assigned.items())


def variations(b, gen, stats):
    for l in (100, 2000, 10**6, 10**40):
        B = log(l/log(l))
        for _ in range(200):
            h = gen.uniform(-1, log(1+B)+1)
            t = -4*h*l
            z = beta(l, t)
            pi, rho, tau = probability(b, z)
            sign = gen.choice([-1, 1])
            d = gen.randrange(b)
            after = beta(l, t+sign*(1-d))
            next_tau = probability(b, after)[2]
            target = (rho+d*z)/tau
            assert abs(sign*target-(sign*d+sign*(1-d)*rho/tau)) < 1.e-11
            assert abs(log(tau/next_tau)) <= 10*b*b/l+1.e-12
            assert abs(exp(-B)-log(l)/l) <= 1.e-10*exp(-B)
            stats["one-digit identities"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts, rng = Counter(), Random(115)
    for radix in (2, 3, 4):
        for start in (-18, -6, 0):
            tree(radix, 5 if radix == 2 else 3, start, counts)
        for _ in range(2):
            tree(radix, 6 if radix == 2 else 3, -8, counts, rng)
        variations(radix, rng, counts)
    assert min(counts['zero neighbor'], counts['nonzero neighbor']) > 0
    print(dict(counts))
