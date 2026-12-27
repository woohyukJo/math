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


def directed_tests(b, rng, counts):
    D = b-1
    m = D
    while m % 2 == 0:
        m //= 2
    k = D//m
    for _ in range(50):
        H = 3*D
        P = b**3
        B = rng.randrange(-b//5, b//5)
        post = P-H-B
        outer = 3
        x = rng.randrange(H+1)
        x += -(x+2-B) % k
        f = x+s(x, b)
        # Force the second offset on the next stable phase.
        y = rng.randrange(min(P, post-D))
        y += (2*(x+2-B)-(y+2-B)) % D
        d = y-f
        assert (d-(2-B)) % D == 0
        if d <= outer:
            assert y <= x+s(x, b)+outer
            counts["small jump"] += 1
            continue
        if d > post+1-D:
            assert y > P-H-B-D
            counts["row correction"] += 1
            continue
        theta, rem = divmod(post+1-d, D)
        assert rem == 0 and theta >= 1
        length = d-outer
        assert outer+length-1+D*theta == post
        assert outer+length+f == y
        if length+theta < 500:
            V = (b**length-1)//D
            Y = V*b**theta*P**2
            assert Y+x+s(Y+x, b)+outer == Y+y
            counts["actual direct jump"] += 1
        counts["chosen drift"] += 1


def abstract_orbits(counts):
    for g in range(2, 8):
        for ell in (g, 2*g):
            for i in range(ell):
                P = g*100
                prior = (i-P-1) % ell
                assert (prior+P) % ell == (i-1) % ell
                assert (prior+P+1) % ell == i
                counts["adjacent phases"] += 1
        # With at least one ordinary small member, a non-small or early
        # member would have a first such index in the predicted order.
        for word in product(range(3), repeat=g):
            if min(word) != 0 or max(word) == 0:
                continue
            assert any(word[i-1] == 0 and word[i] != 0 for i in range(g))
            counts["cyclic forcing"] += 1
        for coeff in product(range(5), repeat=g):
            if max(coeff)-min(coeff) < 3:
                continue
            for level in range(max(coeff), min(coeff)+1, -1):
                assert any(level >= x+2 for x in coeff)
            assert min(coeff)+2 < max(coeff)
            counts["coefficient span"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    stats = Counter()
    random = Random(84)
    for base in (*range(12, 48), 64, 100, 135, 1000):
        signed_cuts(base, random, stats)
        directed_tests(base, random, stats)
        small_placements(base, random, stats)
        projected_deficits(base, random, stats)
    abstract_orbits(stats)
    print(dict(stats))
