"""Arithmetic and finite orbit checks for QuadraticWindows.

These test the shifts, labels and distinct initial rows. They do not
numerically certify the asymptotic finite-rank theorem.
"""
from collections import Counter
from math import ceil, isqrt, log, sqrt
from random import Random

from verify_split_rows import digits


def placement(b, rng, counts):
    D = b-1
    for _ in range(400):
        N = rng.randrange(10**13, 10**15)
        e = rng.randrange(0, N//2)
        # Round the small logarithmic term exactly before adding D*N.
        v = int((b+1)*log(N, b))
        threshold = N**(b+1)
        while b**v < threshold:
            v += 1
        assert b**(v-1) < threshold
        k0 = (D*N+e+1+v+6*b+b-1)//b
        assert k0 <= N
        diff = k0-6*b-(e+D*(N-k0)+1)
        assert diff >= v and b**diff >= k0**(b+1)
        counts["every upper window"] += 1
        e = rng.randrange(100)
        E2 = 2*e+D*N
        P, h = 1, 0
        while P*(1+b) < E2:
            P *= b
            h += 1
        assert abs(2*P-E2)*(b+1) <= (b-1)*E2
        gap = sqrt(N*log(N))
        k = ceil(abs(2*P-E2)/D + 6*gap)
        assert 0 < k < N
        for delta in (0, -1, 1):
            d = e+D*(N-k)//2 + delta*int(2*D*gap)
            assert 1 <= d+1 <= P-D*h-b-2
            assert P+D*h+3*D <= d+1+D*(k-1) < b*b*P*P
            counts["mean prefix"] += 1


def middle(n, b):
    # A word of n digits with central weight, allowing leading zeros.
    D = b-1
    q, r = divmod(D*n//2, D)
    return (r+1)*b**q-1


def prefixes(b, rng, counts):
    D = b-1
    for h in range(2, 13):
        P = b**h
        k = 2*h+5
        e = rng.randrange(b)
        S = P-D*h-b-6-e
        if S < 2*D:
            continue
        n = 2*(S-1)//D
        j = S-D*n//2
        d = P-D*h-b-5
        assert 1 <= j <= D
        assert e+j+D*n//2+1 == d
        assert d+1 <= P-D*h-b-2
        assert P+D*h+3*D <= d+1+D*k < b*b*P*P
        assert abs((n+2+k)*D-2*P) <= 20*b
        if n < 1800:
            q = j*b**(n+1)+middle(n, b)*b+1
            assert q % b == 1 and digits(q, b)+e == d
            assert digits(q+1, b)+e == d+1
            assert digits(q-1, b)+e == d-1
            counts["constructed prefix"] += 1
        counts["central weight"] += 1


def central_peak(b, counts):
    row = [1]
    for n in range(1, 60):
        row = [sum(row[max(0, i-b+1):i+1]) for i in range(len(row)+b-1)]
        assert sum(row) == b**n
        assert row == row[::-1]
        i = (b-1)*n//2
        assert max(row) == row[i]
        assert row[i]*4*b*isqrt(n) >= b**n
        counts["central mass"] += 1


def orbit(b, h, e, counts):
    D = b-1
    m = D//(D & -D)
    P, k, a = b**h, 2*h+5, b+5
    d = P-D*h-a
    full, rem = divmod(d-e-1, D)
    q = ((rem+1)*b**full-1)*b+1
    Y = q*b**k
    assert digits(q, b)+e == d and q % b == 1
    for residue in {0, 1 % m, m//2}:
        seen = set()
        for f in (4, 6, 8):
            v = P*f//16
            v += (Y-1-v+e-residue) % m
            x = Y-1-v
            assert (x+e) % m == residue
            x += e+digits(x, b)
            w = P-d-D*k+1+v+digits(v, b)
            for t in range(max(3, P//(90*b))):
                assert 0 <= w < P
                assert x == Y+(t+1)*P-1-w
                assert x not in seen
                seen.add(x)
                assert (x+e) % m == pow(2, t+1, m)*residue % m
                x += e+digits(x, b)
                w += digits(w, b)+a-digits(t, b)
                counts["physical rows"] += 1
            counts["placed starting points"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    gen = Random(128)
    for base in (8, 10, 12, 20, 41, 127, 1024):
        placement(base, gen, stats)
        prefixes(base, gen, stats)
        if base <= 20:
            central_peak(base, stats)
    for b0, h0 in ((2, 9), (3, 6), (4, 5), (6, 4), (7, 4), (8, 3), (10, 3), (12, 3)):
        for shift in (0, 7):
            orbit(b0, h0, shift, stats)
    print(dict(stats))
