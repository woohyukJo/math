"""Integer checks for StableRecords. No asymptotic cutoffs are inferred."""

from collections import Counter
from random import Random

from verify_critical_passages import s


def signed(b, k, x):
    assert -b**k <= x < b**k
    return s(x, b) if x >= 0 else (b-1)*k-1-s(-1-x, b)


def record(path, clock, target):
    for i, x in enumerate(path[:clock+1]):
        if x >= target:
            return clock-i, x-target
    if len(path) > clock:
        return (-1, target-1-path[clock])
    return None


def decode(item):
    tau, w = item
    if tau == -1:
        return 0, -1-w
    return -tau, w


def tag(item, a, D):
    u, z = decode(item)
    return pow(2, -u, D)*(z-u+a-1) % D


def transfer(b, n, v, a, prev, path, q, counts):
    B, L, D = b**n, b**(n+v), b-1
    u, z = decode(prev)
    while u < B and z < L:
        if not (-B <= u < B and -L <= z < L):
            return None
        assert q*L+z == path[q*B+u]
        z += signed(b, n+v, z)+a-signed(b, n, u)
        u += 1
        assert q*L+z == path[q*B+u]
        counts["signed transitions"] += 1
    nxt = (B-u, z-L) if z >= L else (-1, L-1-z)
    assert nxt == record(path, (q+1)*B, (q+1)*L)
    assert tag(nxt, a, D) == pow(2, B, D)*tag(prev, a, D) % D
    counts["predecessor hits" if prev[0] >= 0 else "predecessor misses"] += 1
    return nxt


def run(b, n, v, a, counts):
    B, L, D = b**n, b**(n+v), b-1
    transfers = {}
    for entry in range(min(2*b+2, L)):
        path = [entry]
        for t in range(b*B):
            x = path[-1]
            y = x+s(x,b)+a-s(t,b)
            if x < b*L:
                z = b*L-1-x
                assert b*L-1-y == z+s(z,b)-a-D*v-s(b*B-1-t,b)
                counts["complements"] += 1
            if y < 0:
                break
            path.append(y)
        for q in range(1, b):
            prev = record(path, q*B, q*L)
            if prev is None or len(path) <= (q+1)*B:
                continue
            if prev[0] >= B:
                continue
            nxt = transfer(b, n, v, a, prev, path, q, counts)
            if nxt is not None:
                assert transfers.setdefault(prev, nxt) == nxt
    assert len(set(transfers.values())) <= len(transfers)
    if transfers:
        counts["finite partial functions"] += 1


def higher_orders(b, rng, counts):
    for _ in range(300):
        n, v = 3, rng.randrange(-1, 2)
        r = rng.randrange(1, 6)
        j = rng.randrange(1, b)*b**r
        C, U = j*b**n, j*b**(n+v)
        k = n+r
        z = rng.randrange(-b**(k+v), b**(k+v))
        u = rng.randrange(-b**k, b**k)
        assert s(U+z, b)-s(C+u, b) == signed(b,k+v,z)-signed(b,k,u)
        counts["changes of order"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    random = Random(41)
    for base in range(3, 15):
        higher_orders(base, random, tally)
        for exponent in (-1, 0, 1):
            for coefficient in (-1, 0, 1, 2, base-1, base):
                run(base, 2, exponent, coefficient, tally)
    assert tally["predecessor misses"] and tally["predecessor hits"]
    print(dict(tally))
