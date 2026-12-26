"""Independent integer checks of the phase action and cyclic counts."""

from collections import Counter
from math import gcd
from random import Random

from verify_single_drift import digits


def factors(b, ell):
    g, u = 1, ell
    while gcd(u, b) > 1:
        d = gcd(u, b)
        g, u = g*d, u//d
    return g, u


def phase_checks(b, ell, rng, counts):
    g, u = factors(b, ell)
    Q0 = 0 if u == 1 else g*pow(g, -1, u) % ell
    assert Q0 % g == 0 and (Q0-1) % u == 0
    assert gcd(1+(b-1)*Q0, ell) == 1
    v = [rng.randrange(5) for _ in range(g)]
    for Q in (Q0, pow(b, ell+1, ell), pow(b, 2*ell+5, ell)):
        P = b*Q

        def shift(p):
            return (p+v[p % g]*Q) % ell

        def unshift(p):
            return (p-v[p % g]*Q) % ell

        def next_tag(p):
            return shift((unshift(p)+1+(b-1)*Q) % ell)

        p = rng.randrange(ell)
        seen = set()
        for j in range(ell+2, 2, -1):
            term = (p+(j+v[p % g])*Q) % ell
            assert shift((p+j*Q) % ell) == term
            assert unshift(shift(p)) == p
            following = (p+P+1) % ell
            rotated = (following+(j-1+v[following % g])*Q) % ell
            assert next_tag(term) == rotated
            assert rotated % g == (term+1) % g
            seen.add(term)
            p = following
            counts["phase advances"] += 1
        if Q == Q0:
            assert len(seen) == ell
            counts["full periods"] += 1

    size = 2*g+3
    for r in range(g):
        tally = Counter((r+i) % g for i in range(size))
        assert min(tally.values()) == size//g
        assert sum(tally[i] for i in range(g) if v[i] == 1) == sum(
            v[(r+i) % g] == 1 for i in range(size))
        counts["cyclic strings"] += 1


def actual_blocks(b, stats):
    """Count physical steps to the next cut directly, on short blocks."""
    D = b-1
    h = 2
    H, P = D*h, b**h
    C = 1
    for j in range(1, min(5, b-1)):
        d = P-H-C-j
        for start in range(P):
            i, w, x = 0, P-1-start, start
            steps = repeats = 0
            while x < P**2 and -P <= w < P and i < P:
                assert x == (i+1)*P-1-w
                if w < 0:
                    W = w+H+C+j-digits(b,i+1)-digits(b,-1-w)
                else:
                    W = w+digits(b,w)+C+j-digits(b,i)
                x += d+digits(b,x)
                steps += 1
                if W >= P:
                    repeats += 1
                    w = W-P
                else:
                    w = W
                    i += 1
                assert x == (i+1)*P-1-w
            if i != P or repeats != 1 or not P**2 <= x < P**2+P:
                continue
            assert steps == P+1
            before = -2*(start+d)
            after = -2*(x-P**2+d+1)
            assert (after-pow(2,P+1,D)*before) % D == 0
            stats["one repetition and a full clock"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    rng = Random(45)
    for base in range(4, 66):
        for length in range(1, base):
            phase_checks(base, length, rng, stats)
        if base <= 14:
            actual_blocks(base, stats)
    assert stats["one repetition and a full clock"]
    print(dict(stats))
