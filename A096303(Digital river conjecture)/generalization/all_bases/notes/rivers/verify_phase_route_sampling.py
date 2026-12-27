"""Integer checks for PhaseRouteSampling, with assertions enabled.

The finite collisions exercise the placement. They give no infinite family.
"""

from collections import Counter
from itertools import product
from random import Random

from verify_exit_stream import digit_sum as s


def path(x, b, d, bound):
    result = {}
    while x < bound:
        result[x] = len(result)
        x += s(x, b) + d
    return result


def finite_example(counts):
    # A whole row test including a carry and a later unequal-time meeting.
    b, p, r, B, L = 15, 3, 1, 12, 1
    P, Q, W = b**p, b**(p-1), b**(2*p+r)
    D, m = b-1, 7
    q = b-L
    Z, d0 = q*P*Q, P-D*p-B-q
    phases = (1, 2, 4)
    ys = [Z+(v-Z-d0) % m for v in phases]
    paths = [path(y, b, d0, W) for y in ys]
    for j, u in product(range(4), repeat=2):
        y = Z+j*P+u
        phase = (y+d0) % m
        if phase not in phases:
            continue
        i = phases.index(phase)
        t = (i-j) % len(phases)
        line = path(y, b, d0, Z+P*Q)
        common = next(z for z in line if z in paths[t])
        assert line[common]+j == paths[t][common]
        counts["local row"] += 1

    meet = next(z for z in paths[0] if z in paths[1])
    assert P**2 < meet < W and meet == 67705401
    assert paths[0][meet] == paths[1][meet]+1
    counts["later local meeting"] += 1
    j, U = 3, 10
    H = U*W+Z+j*P+1
    d = d0-s(U, b)
    A = (2-d) % D
    assert H % D == 0 and (s(U, b)-d0-A+2) % D == 0
    for t in (0, 1):
        x = H+t+1
        assert (x+d) % m == phases[(t+j) % len(phases)]
        translated = path(x, b, d, U*W+meet+1)
        assert translated[U*W+meet]+j == paths[t][meet]
        counts["translated meeting"] += 1


def prefix_choices(b, rng, counts):
    D = b-1
    m = D
    while m % 2 == 0:
        m //= 2
    if m == 1:
        return
    ell = 1
    while pow(2, ell, m) != 1:
        ell += 1
    for _ in range(100):
        p = rng.randint(11, 20)
        r = rng.randint(1, 5)
        P, Q, W = b**p, b**(p-1), b**(2*p+r)
        L = rng.randint(1, b)
        B = rng.randint((4*b+4)//5, b)
        q = b-L
        Z, d0 = q*P*Q, P-D*p-B-q
        a = B-L+1
        for u in range(q, b+1):
            coeff = P-D*p-d0-s(u, b)
            assert coeff == (B+q-u if u < b else a+D-1)
            counts["cell drift"] += 1
        A = rng.randint(-D, D)
        upper = rng.randrange(P)
        U = b*upper+(d0+A-2-s(upper, b)) % D
        d = d0-s(U, b)
        assert d > 0 and (d-2+A) % D == 0
        # Window eta = b^(-4). Select the higher and lower digits of H.
        hi = P**2 // b**4
        left = Z + hi//3
        size = P**2//b**7
        lower = (left+size-1)//size*size
        assert Z+hi//4 <= lower and lower+size <= Z+hi//2
        block = U*W+lower+rng.randrange(size)
        block -= block % (P*b)
        i, t = rng.randrange(ell), rng.randrange(ell)
        rowdigit = (i-t-(block-Z-U*W)//P) % ell
        H = block+rowdigit*P+P//(3*b**4)
        H += (-H) % D
        j, u = divmod(H-U*W-Z, P)
        assert j % ell == (i-t) % ell
        assert 0 <= j*b**4 <= P and P <= 4*b**4*u <= 2*P
        for sign in (-1, 1):
            x = H+sign*(P//(8*b**4))
            x += (pow(2, i, m)-x-d) % m
            y = x-U*W
            assert 0 <= (y-Z-j*P)*b**4 <= P
            assert x+s(x, b)+d == U*W+y+s(y, b)+d0
            assert (y+d0)*pow(2, -j, m) % m == pow(2, t, m)
            counts["chosen rotation"] += 1


def interleaving(counts):
    for b in (2, 3, 4):
        # Two successful digit tests using positions (4,2) and (6,3).
        # Each prescribed digit depends on all more significant digits.
        freq = Counter()
        for digits in product(range(b), repeat=7):
            def match(j):
                required = (j-sum(digits[j+1:])) % b
                return digits[j] == required
            freq[match(4) and match(2), match(6) and match(3)] += 1
        for event in product((False, True), repeat=2):
            assert freq[event] == b**3*(b**2-1)**event.count(False)
            counts["interleaved patterns"] += freq[event]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    stats = Counter()
    random = Random(104)
    finite_example(stats)
    for base in (*range(5, 48), 99, 130, 512):
        prefix_choices(base, random, stats)
    interleaving(stats)
    print(dict(stats))
