"""Finite identities in EarlyCuts. The analytic estimates are separate."""
from collections import Counter
from itertools import product
from random import Random


def s(x, b):
    n = 0
    while x:
        x, d = divmod(x, b)
        n += d
    return n


def obstruction(stats):
    # 1 means listed, in increasing order of block index.  Compare all
    # possible patterns subject to propagation by three or more blocks.
    for flags in product(range(2), repeat=16):
        if any(flags[j] and not all(flags[:j-2]) for j in range(3, len(flags))):
            continue
        candidates = [j for j in range(4, len(flags)-3)
                      if not flags[j] and flags[j-4]]
        if candidates:
            assert not flags[-1]
            assert max(candidates)-min(candidates) <= 6
            assert len(candidates) <= 7
        stats["propagation patterns"] += 1


def indices(gen, stats):
    for _ in range(8000):
        # K in [N/2, 2N/3], with the shift from the common center
        # bounded here by 1/200 of N.
        N = gen.randint(100000, 9000000)
        K = gen.randint((N+1)//2, 2*N//3)
        delta = gen.randint(-(N//200), N//200)
        for j in ((4*N+99)//100-delta, 12*N//100-delta):
            assert 3*K <= j*100 <= 38*K
            assert 4 < j <= 40*K//100-3
            assert (j-1)*100 >= 2*K
        assert 40*K//100+3 < 80*K//100
        stats["common coefficients"] += 1


def local_exit(x, d, P, b):
    while x < P*P:
        x += s(x, b)+d
    return x-P*P


def cuts(gen, stats):
    for _ in range(108):
        b = gen.randrange(7, 21)
        D = b-1
        m = D//(D & -D)
        h = 3 if b <= 13 and gen.randrange(2) else 2
        P, H = b**h, D*h
        top = gen.randint(1, b-3)
        j = gen.randint(0, top)
        C = gen.randint(-b//4, 0)
        d = P-H-C-j-D+1
        x0 = gen.randrange(P+H+1)
        # The same original entrance must give the same first offset
        # for all placements of a fixed terminal segment.
        common = None
        for q in (1, 2, gen.randrange(2, b), b-1):
            Y = q*b*P*P
            e = d-q
            assert s(q*b, b)+e == d and e > 0
            assert e+D*(2*h+2) < P*P
            assert Y+P*P <= b**(2*h+2)
            assert (q-1)*b*P*P+P*P < Y-(top-j+1)*P*P
            offset = x0
            X = Y-(top-j+1)*P*P+offset
            for v in range(top-j+1, 0, -1):
                a = P-H-C-(j+v-1)
                assert s(q*b-v, b)+e == a
                assert (X+e-offset-a) % D == 0
                assert 0 <= offset < P*P
                offset = local_exit(offset, a, P, b)
                while X < Y-(v-1)*P*P:
                    X += s(X, b)+e
                assert X == Y-(v-1)*P*P+offset
                assert offset <= P+H+2*b
                stats["blocks"] += 1
            if common is None:
                common = offset
            assert offset == common
            assert (X+e-offset-d) % m == 0
            for row in (0, 1):
                phase = ((offset+d)*pow(2, -row, m)) % m
                rep = (phase-d) % m
                assert 0 <= rep < m
                assert (pow(2, row)*(Y+rep+e)-X-e) % m == 0
                stats["corrected phases"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(193)
    counts = Counter()
    obstruction(counts)
    indices(rng, counts)
    cuts(rng, counts)
    print(dict(counts))
