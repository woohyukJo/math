"""Integer checks for SparseSteps and ShortPrograms, not large-base cutoffs."""
from collections import Counter
from math import gcd
from random import Random

from verify_single_drift import digits, length, order, switch


def big_pair(b, N, i, t):
    assert N//2 < i <= N and gcd(b, i) == 1
    Q = b**length(b, N*N)
    w = (Q-1)//i
    mod = b**(t+1)
    ell = (b**t-1)*pow(i, -1, mod) % mod
    assert order(b, 1+i*ell) == t
    return ((w+1+ell*Q, w+ell*Q), (w, w+1))


def columns(b, rng, stats):
    D = b-1
    for N in (13, 26, 53):
        i = N-(N+1) % b
        if i <= N//2:
            continue
        for t in (1, 3, 14, 70):
            pairs = big_pair(b, N, i, t)
            for j in range(1, N+1):
                value = sum(digits(b, j*x)-digits(b, j*y) for x, y in pairs)
                assert value == (-D*t if j == i else 0)
                stats["large adjustments"] += 1
        # Assemble the actual baseline, a connection, and a bounded column.
        k = next(k for k in range(N, N//2, -1) if k % b and k != i)
        B = b**9
        S = [0]*(N+1)
        S[i], S[k] = -17*D, 2*D
        slots = [(0, D), *big_pair(b, N, i, 17), *([switch(b, k, N)]*2)]
        Z, v = 0, D*B
        for x, y in slots:
            n = 1+length(b, N*(x+y+1))
            V = b**n
            Z = Z*V**20+x*V**10+V**8-1-V**2*y
            v += 8*D*n
        assert Z % D == v % D == 0
        for j in range(1, N+1):
            T = digits(b, j*Z)-v
            assert T == -D*B-digits(b, j*D)+S[j]
            if j % b == 0:
                assert T == digits(b, j//b*Z)-v
            stats["combined translations"] += 1


def gain(b, f, j, x):
    D = b-1
    assert -b**f < x < b**f
    if x >= 0:
        return digits(b, x)
    return D*(f+order(b, j))-1-digits(b, -1-x)


def choose(b, gaps, gamma):
    D = b-1
    for r in range(6, 9+(10*D+12)*len(gaps)):
        p = b**r
        accept = True
        for z in gaps:
            if z < 0:
                if not (-z <= p//b**5 or -z >= p*b*b):
                    accept = False
                    break
            elif z > 0:
                s = digits(b, z)
                if s < 3*D:
                    if z//p % b+gamma >= b or (z+s+gamma)//p % b+gamma >= b:
                        accept = False
                        break
                elif digits(b, z+gamma*p) < 3*D:
                    accept = False
                    break
        if accept:
            return gamma*p
    raise AssertionError("insufficient trial range")


def groups(b, rng, stats):
    D = b-1
    f = 74
    B = b**f
    for test in range(120):
        v = b*rng.randint(2, 30000)
        initial = [0, 1, -1, b-1, 1-b, b**8-2, b**12-1, -b**7]
        initial.extend(rng.randint(-b**18, b**18) for _ in range(3))
        gaps = initial.copy()
        theta = None
        gamma = rng.randint(1, D)
        for j in range(v+b-2, v-2, -1):
            if j != v-1:
                theta = choose(b, gaps, gamma)
                assert digits(b, theta) == gamma
            coef = gain(b, f, j, theta)
            adj = []
            for z in gaps:
                diff = gain(b, f, j, theta+z)-coef
                if j != v-1:
                    if z < 0:
                        assert diff >= 4*D
                    if z > 0:
                        assert diff >= 1
                x = j*D*B+theta+z
                assert digits(b, x)-digits(b, j*D) == diff+coef
                adj.append(z+diff)
                stats["low updates"] += 1
            gaps = adj
            theta += coef
            gamma = theta % D or D
        for x, y in zip(initial, gaps):
            assert not y or y > x
            stats["group comparisons"] += 1


def charts(b, rng, stats):
    # Before and after the placement of tall powers, check equations (5)
    # and the low-part chart by direct digits at a much smaller spacing.
    D = b-1
    m = D//(D & -D)
    for _ in range(100):
        A = rng.randrange(-b, b)
        d = b**4-5*D
        s0 = 3*D+(A-1) % D
        d0 = d-s0
        N = rng.randrange(25, 56)
        f = 15
        B = b**f
        R = N*D*B+s0+5*D
        tau, w = rng.randint(1, 10), rng.randint(0, b)
        r = R+A+w+digits(b, w)+digits(b, tau)
        zeta = (1-A-tau-w) % m
        for j in range(N, N-13, -1):
            u = tau-1-(N-j)
            y = r-j*D*B
            T = -D*B-digits(b, j*D)
            c = d0+A+digits(b, u-1) if u >= 1 else 0
            r += digits(b, r)+T+c
            assert r == (j-1)*D*B+y+gain(b, f, j, y)+c
            assert (r+max(u-1, 0)+pow(2, N-j+2, m)*zeta) % m == 0
            stats["lead corrections"] += 1
        q = 1
        W = b**q*D
        lam = b+rng.randint(15, 25)
        small_d = 5*D+1
        v = D*lam-W+small_d-1
        assert small_d >= s0 and v > 0
        j = rng.randint(1, 12)
        r = rng.randrange(b**q)
        U = (b**s0-1)//D
        X = U*b**lam
        x = X-1-j*W-r
        next_x = x+digits(b, x)+small_d-s0
        assert X-1-next_x == (j-1)*W+r+digits(b, r)+digits(b, j*D)-v
        stats["place values"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(198)
    counts = Counter()
    for base in (2, 3, 4, 6, 7, 10, 12, 17, 24, 37):
        groups(base, gen, counts)
        columns(base, gen, counts)
        charts(base, gen, counts)
    print(dict(counts))
