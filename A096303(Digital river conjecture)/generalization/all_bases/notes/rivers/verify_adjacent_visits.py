"""Finite checks for AdjacentVisits. No asymptotic passage test."""
from collections import Counter
from math import gcd
from random import Random


def recover_indices(data):
    for p in range(7, 86, 3):
        for A in range(90, 158):
            for r0 in range(2, 40):
                nums = {
                    A+p+e-r for e in (0, 1) for r in range(r0, r0+3)
                }
                possible = {i//2 for i in nums if i % 2 == 0}
                assert max(nums)-min(nums) == 3
                assert len(possible) == 2
                data["two possible indices"] += 1


def phase_tests(data):
    for b in range(4, 140):
        D = b-1
        m = D//(D & -D)
        if m == 1:
            continue
        for h in range(3, 10):
            Q = b**(h-1)
            sigma = lambda i, p: (pow(2, i, D)*p) % D
            for p in range(D//m, D, D//m):
                for j in (3, 6, 13):
                    u = j//3
                    v = j-u
                    tag = sigma(v*Q, sigma(u*Q, p))
                    prev = sigma((j-1)*Q, sigma(b*Q+1, p))
                    assert tag == sigma(j*Q, p)
                    assert prev == sigma(1+D*Q, tag)
                    data["phase steps"] += 1


def orbit_counts(gen, data):
    for _ in range(1600):
        length = gen.randrange(1, 55)
        hop = gen.randrange(1, 200)
        t = length//gcd(length, hop)
        N = gen.randrange(1, 60)
        F = gen.randrange(1, 15)
        M = Counter()
        for _ in range(F):
            a = gen.randrange(length)
            M.update((a-i*hop) % length for i in range(N))
        assert sum(M.values()) == N*F
        unseen = set(range(length))
        total = 0
        while unseen:
            a = min(unseen)
            orb = [(a+i*hop) % length for i in range(t)]
            unseen.difference_update(orb)
            visits = sum(M[i] for i in orb)
            assert visits % N == 0
            f = visits//N
            assert max(M[i] for i in orb) <= f*((N+t-1)//t)
            # Any integer counts satisfying the pair bound are allowed.
            n = {i: gen.randrange(1, 6) for i in orb}
            for i in orb:
                j = (i-hop) % length
                n[i] = max(n[i], (M[i]+2*n[j]-1)//(2*n[j]))
            assert all(M[i] <= 2*n[i]*n[(i-hop) % length] for i in orb)
            assert N*min(N, t)*f <= 4*sum(n.values())**2
            total += sum(n.values())
        assert N*min(N, t)*F <= 4*total**2
        data["orbit counts"] += 1


def paths(gen, data):
    for _ in range(1500):
        j = gen.randrange(250, 700)
        A = gen.randrange(900, 1200)
        r = gen.randrange(max(1, A-2*j+3), A-j-12)
        length = A-j-r
        repeat = gen.randrange(length+3)
        index = j+r
        u = 0
        while index < A:
            index += int(u != repeat)
            u += 1
        e = u-length
        assert u < j and e in (0, 1) and 2*j == A+(j-u)+e-r
        data["first visits"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(130)
    stats = Counter()
    recover_indices(stats)
    phase_tests(stats)
    orbit_counts(rng, stats)
    paths(rng, stats)
    print(dict(stats))
