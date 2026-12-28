"""Integer tests of the coordinate transfers in ExactFloor."""
from collections import Counter
from random import Random

from verify_third_passage import digit_sum as s


def transfers(b, rng, counts):
    D = b-1
    for _ in range(220):
        h = rng.randrange(5, 22)
        n = h+rng.randrange(-2, 10)
        P, T = b**h, b**n
        a = rng.randrange(-D, D+2)
        j = rng.randrange(1, b)
        u, y = rng.randrange(T), rng.randrange(P)
        t, x = j*T+u, j*P+y
        assert x+s(x, b)+a-s(t, b)-j*P == y+s(y, b)+a-s(u, b)
        assert (x-t+a-1-y+u-a+1) % D == 0
        counts["matched"] += 1
        if j+1 < b:
            t = j*T+T//b+rng.randrange(T-T//b)
            x = (j+1)*P+y
            assert s(x, b)-s(t, b) == s(y, b)-s(t-j*T-T//b, b)
            counts["delayed excess"] += 1
        t = j*T+u
        h0 = rng.randrange(1, min(P, 5*h*b))
        x = j*P-h0
        v = x+s(x, b)+a-s(t, b)-j*P
        assert v == D*h+a-h0-1-s(h0-1, b)-s(u, b) <= D*h+a-2
        counts["fresh launch"] += 1
        w = rng.randrange(10)
        high = (b**w-1)//D
        x, t = y, u
        assert x+s(x, b)+a-s(t, b) == x+s(x, b)+a+w-s(t+high*T, b)
        assert (w-high*T) % D == 0
        counts["padded coefficient"] += 1


def cycles(b, counts):
    D = b-1
    m = D//(D & -D)
    stable = D//m
    unseen = set(range(stable, D, stable))
    while unseen:
        first = min(unseen)
        x, cycle = first, []
        while x in unseen:
            cycle.append(x)
            unseen.remove(x)
            x = 2*x % D
        assert x == first
        ell = len(cycle)
        T = pow(b, b.bit_length()+1, ell)
        orbit = {cycle[i*T % ell] for i in range(ell)}
        for p in orbit:
            assert {p*pow(2, i*T, D) % D for i in range(1, b)} == orbit
            counts["tag cover"] += 1


def index_sets(rng, counts):
    for N in range(8, 130):
        diffs = sorted(rng.choices(range(-3, 7), k=N+2))
        ns = [h+d for h, d in enumerate(diffs, N)]
        failures = [j for j in range(N+1) if ns[j+1] != ns[j]+1]
        assert len(failures) <= diffs[-1]-diffs[0]
        if N > 10:
            good = max(j for j in range(N+1) if j not in failures)
            assert N-good <= len(failures)
        counts["plateau sizes"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(256)
    tally = Counter()
    for radix in range(4, 101):
        transfers(radix, rng, tally)
        cycles(radix, tally)
    index_sets(rng, tally)
    print(dict(tally))
