"""Finite identities for StationaryCycles, PowerStops and PowerPrograms."""
from collections import Counter
from math import gcd
from random import Random

from verify_single_drift import digits, length, switch
from verify_sparse_steps import big_pair


def F(b, x):
    return x+digits(b, x)


def labels(b):
    D = b-1
    two = D & -D
    seen = {0}
    for x in range(two, D, two):
        if x in seen:
            continue
        y, group = x, []
        while y not in seen:
            seen.add(y)
            group.append(y)
            y = 2*y % D
        assert y == x
        yield group


def stationary(b, stats):
    D = b-1
    a = (b+1)//2
    start = b+1-a
    stops = {}
    for y in range(start, start+D):
        assert start <= F(b, y)-a < start+D
        stats["invariant inputs"] += 1
    # Use the demonstrated invariant interval. No inference about the
    # minimum subtraction is made from a sample of smaller subtractions.
    for group in labels(b):
        L = b-min(z for z in group if 2*z > D)
        assert 1 <= L <= a
        for i, z in enumerate(group):
            assert F(b, L+z)-L == L+group[(i+1) % len(group)]
            stats['explicit cycle'] += 1
        y = start+(group[0]+a-start) % D
        for p in group:
            assert (y-a) % D == p
            for exponent in (3, 5, 9):
                Y = b**exponent
                assert F(b, Y+y)-(a+1) == Y+F(b, y)-a
                assert (Y+y-(a+1)) % D == p
                stats["translated points"] += 1
            stops[p] = y
            y = F(b, y)-a
    for q in (1, 2, 3*b+1):
        Y, A = q*b**5, a+1
        for y in range(Y-A, Y):
            assert F(b, y)-A > y
            stats["barrier points"] += 1
    return stops


def short_cycles(b, stats):
    # Enumerate cycles contained in a small interval only.
    H = 3*b*b
    for a in range(1, (b+1)//2+2):
        seen = set()
        first = {p: b-min(z for z in group if 2*z > b-1)
                 for group in labels(b) for p in group}
        for start in range(H):
            if start in seen:
                continue
            x, path, at = start, [], {}
            while 0 <= x < H and x not in seen:
                at[x] = len(path)
                seen.add(x)
                path.append(x)
                x = F(b, x)-a
            if x not in at:
                continue
            orbit = path[at[x]:]
            assert max(orbit)-min(orbit) <= b**4+a
            phase = (x-a) % (b-1)
            if phase:
                assert a >= first[phase]
                if a == first[phase]:
                    assert all(y == a+(y-a) % (b-1) for y in orbit)
                    stats['unique minimum'] += 1
            two = (b-1) & -(b-1)
            assert all((x-a) % two == 0 for x in orbit)
            for power in (b, b*b):
                z = min(orbit)//power
                if z and z == max(orbit)//power:
                    w = [x-z*power for x in orbit]
                    for i, x in enumerate(w):
                        assert F(b, x)-(a-digits(b, z)) == w[(i+1) % len(w)]
                    stats["stripped cycles"] += 1
            stats["cycles through finite cutoff"] += 1


def prepare(b, rng, stats):
    D = b-1
    R = 6*b
    for group in labels(b):
        L = b-min(z for z in group if 2*z > D)
        A = L+1
        H = R+2*D+A+2
        stops = {p: L+p for p in group}
        for _ in range(8):
            n = 16+len(group)//2
            x = [rng.choice(group)+A+D*rng.randint(2, 4+10*b)
                 for _ in range(n)]
            # First take ordinary provisional outputs at stable phases.
            f = sorted(F(b, w)-A for w in x)
            i = next((i for i in range(n-1) if f[i+1]-f[i] > H), n-1)
            v = f[i]
            r = 1+(R+2*n*H+5)//D
            Y = b**(r+3)
            gamma = (v-1) % D or D
            jump = Y+gamma*b**r-v
            assert jump % D == 0
            g = [F(b, w+jump)-A for w in f]
            for j in range(i+1):
                u = v-f[j]
                expected = D*r-1-u-digits(b, u-1) if u else 0
                assert g[j]-g[i] == expected
            shift = Y+stops[(g[i]-A) % D]-g[i]
            assert shift % D == 0
            assert all(v0 == g[i] or v0 >= g[i]+R for v0 in g)
            y = g[i]+shift
            for _ in range(2*len(group)+1):
                assert y == Y+stops[(y-A) % D]
                y = F(b, y)-A
            y += D*(R//D+1)
            assert y > Y+R
            stats["stops and releases"] += 1


def tables(b, stats):
    D = b-1
    A = (b+1)//2+1
    N = 4*b-1
    i = N-b
    assert N//2 < i-1 and gcd(i, b) == 1 and (i-1) % b
    slots = [(0, A), *big_pair(b, N, i, 13), switch(b, i-1, N)]
    P = b**10
    B0 = b**14
    Z, v = 0, A*B0+A
    for x, y in slots:
        n = length(b, N*(x+y+1))+1
        V = b**n
        Z = Z*V**20+x*V**10+V**8-1-V**2*y
        v += 8*D*n
    assert (Z+A) % D == (v-2*A) % D == 0
    for j in range(1, N+1):
        adj = -13*D if j == i else D if j == i-1 else 0
        T = digits(b, j*Z)-v
        assert T == -A*B0-digits(b, j*A)-A+adj
        for y in (P+4, 5*P-1, 2*P+3):
            r = j*A*B0+y
            assert F(b, r)+T == (j-1)*A*B0+F(b, y)-A+adj
        stats["decreasing coordinates"] += 1
    W = P**3*Z
    d1 = P-11*D
    d = d1-digits(b, Z)
    assert d1 == d+digits(b, W)
    assert (W+v-d+1) % D == 0
    assert (W+A*B0) % D == 0
    for C in range(-2, 6):
        d0 = P//2+(2-C-P//2) % D
        assert d > d0
        R0 = P+(1+A-d0-P) % D
        R = N*A*B0+R0
        assert (d-d0-N*W-R) % D == 0
        for tau in range(1, 5):
            w = tau+1
            y = R0+C+F(b, w)+digits(b, tau)
            zeta = 1-C-tau-w
            for t in range(tau+8):
                u = max(0, tau-1-t)
                assert (y-A+pow(2, t+1, D)*zeta+u) % D == 0
                y = F(b, y)-A+(d0+C+digits(b, u-1) if u else 0)
            stats["lead phases"] += 1


def extra_step(b, rng, stats):
    # Represent the last complement literally at reduced digit lengths.
    D = b-1
    for _ in range(80):
        s0 = rng.randint(1, 2*b)
        d0 = rng.randint(0, 2*b)
        d = d0+s0
        Z = rng.randint(1, b-1)
        width = b
        W = Z*width
        lam = 4*b+rng.randint(30, 65)
        v = D*lam-W+d-1
        U = (b**s0-1)//D
        X = U*b**lam
        assert v > 0
        r = rng.randrange(width)
        x = X-1-r
        assert F(b, x)+d0 == X+W+v-1-F(b, r)
        y = X+W+r
        assert digits(b, y)+d0 == d+digits(b, Z)+digits(b, r)
        stats["extra step and new drift"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    gen = Random(201)
    for base in range(4, 45):
        stationary(base, counts)
        if base <= 22:
            short_cycles(base, counts)
            prepare(base, gen, counts)
            tables(base, counts)
        extra_step(base, gen, counts)
    print(dict(counts))
