"""Finite identities for PhaseRouteCuts and PhaseRouteGap.

No assertion about actual eventual stable records or unbounded coverage is
tested here. Input ranges are chosen to exercise the digit and timing rules.
"""
from collections import Counter
from itertools import product
from random import Random

from verify_exit_stream import digit_sum as s


def signed_cuts(b, rng, counts):
    D = b - 1
    m = D
    while m % 2 == 0:
        m //= 2
    for _ in range(100):
        h = rng.randrange(8, 20)
        P, H = b**h, D*h
        B = rng.randint(-b//5, b//5)
        A = B+D-1
        drift = P-H-B
        t = rng.randrange(0, 6)
        L = P//b**t
        d = L-D*(h-t)-A
        theta, rem = divmod(drift+1-d, D)
        assert rem == 0 and theta == (P-L)//D + 1-t
        assert theta >= 1 and d > h
        assert (d-(2-B)) % D == 0
        # A repunit V of length d-h, then theta zero digits.
        # The digit sums are tested symbolically to avoid huge integers.
        for i in range(D+1):
            prefix_sum = d-h-1+(theta-1)*D+D-i
            assert h+prefix_sum == P-H-B-i
            counts["coefficient"] += 1
        # At an arrival after a miss, x = P-1-v(P).
        low = rng.randrange(1, P//10)
        for x, steps, row in ((P-low, P+1, 1), (H, P, 0),
                              (L+rng.randrange(-h, h+1), P+1, 1)):
            assert 0 <= x < P+H
            phase = (x+d) % m
            incoming = pow(2, -steps, m)*phase % m
            assert pow(2, -row, m)*phase % m == pow(2, P, m)*incoming % m
            counts["backward correction"] += 1
        # Input sign and recovery inequality in the first b^(h-4) steps.
        U = P//b**4
        v = -rng.randrange(1, U+1)
        y = v+U
        i = rng.randrange(U)
        z = (i+1)*P-1-v
        next_v = (i+2)*P-1-(z+s(z, b)+drift)
        assert next_v == v+H+B-s(-1-v, b)-s(i+1, b)
        assert next_v+U == y+s(y, b)+4*D+B-s(i+1, b)
        assert next_v+U >= y+s(y, b)+4*D+B-1-s(i, b)
        counts["signed recovery"] += 1


def small_placements(b, rng, counts):
    # Real high carries, with shorter digit words than the proof needs.
    D = b - 1
    for theta in (1, 2, 7):
        h = 3
        P, H = b**h, D*h
        length = rng.randint(1, 8)
        d = P-H-D*theta
        a = d-length
        V = (b**length-1)//D
        Y = V*b**theta*P**2
        for r in range(D+1):
            at = Y-(r+1)*P**2
            if at < 0:
                continue
            assert s(at, b)+a == d-1+D*theta-r
            for _ in range(5):
                v = rng.randrange(P**2)
                assert s(at+v, b)+a == s(v, b)+d-1+D*theta-r
                counts["actual block"] += 1
        assert s(Y, b)+a == d


def projected_deficits(b, rng, counts):
    D = b - 1
    Q = b**9
    for _ in range(150):
        a = rng.randrange(-D, D+1)
        t = rng.randrange(Q)
        x = rng.randrange(Q)
        j = rng.randrange(1, b)
        actual = j*Q+x+s(j*Q+x, b)+a-s(j*Q+t, b)
        translated = x+s(x, b)+a-s(t, b)
        assert actual == j*Q+translated
        assert (j+1)*Q-1-actual == Q-1-translated
        counts["projected deficit"] += 1


def abstract_orbits(counts):
    for g in range(2, 8):
        for ell in (g, 2*g):
            for i in range(g):
                # Every predicted index advances by 1 modulo g.
                P = g*100
                for j in range(i, ell, g):
                    prior = (j-P-1) % ell
                    prior2 = (j-P-2) % ell
                    assert prior % g == (i-1) % g
                    assert prior2 % g == (i-2) % g
                    assert (prior+P) % ell == (prior2+P+1) % ell
                    counts["adjacent phases"] += 1
        # 0 denotes a highest coefficient, 3 denotes at least three lower.
        for depth in product(range(4), repeat=g):
            if min(depth) != 0 or any(depth[i] == depth[i-1] == 0 for i in range(g)):
                continue
            for i in range(g):
                if depth[i] != 0 or depth[i-1] != 3 or depth[i-2] not in (0, 3):
                    continue
                named = [z > 0 for z in depth]
                tiny = [named[j] or named[j-1] for j in range(g)]
                known = [z == 0 and named[j-1] or z >= 3 and tiny[j-1]
                         for j, z in enumerate(depth)]
                assert known[i-1] and known[i-2]
                counts["orbit pattern"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    stats = Counter()
    random = Random(84)
    for base in (*range(12, 48), 64, 100, 135, 1000):
        signed_cuts(base, random, stats)
        small_placements(base, random, stats)
        projected_deficits(base, random, stats)
    abstract_orbits(stats)
    print(dict(stats))
