"""Integer tests for PulseProfile. No limit or front is estimated here."""
from collections import Counter
from fractions import Fraction
from random import Random

from verify_split_rows import digits


def exact_cells(b, h, A, x, cells, counts):
    D = b-1
    H = D*h
    P, Q = b**h, b**(h-1)
    d = P-H-A
    X, i, v, n = x, 0, P-1-x, 0
    assert x < P and d > 0
    for p in range(cells):
        assert i == p*Q and p+1 < b
        a = A-p
        while i < (p+1)*Q:
            t = i-p*Q
            assert 0 <= t < Q and -P <= v < P
            assert X == (i+1)*P-1-v
            assert (X+d+v-t+a-1) % D == 0
            if v >= 0:
                raw = v+digits(v, b)+a-digits(t, b)
            else:
                raw = v+H+a-digits(t+1, b)-digits(-1-v, b)
                counts["negative"] += 1
            X += d+digits(X, b)
            n += 1
            if raw >= P:
                v = raw-P
                counts["reset"] += 1
            else:
                v = raw
                i += 1
            assert X-n*P == (i+1-n)*P-1-v
            counts["ordinary"] += 1
        # A missed deadline can charge a hold on the next input.
        if 0 <= v and v+digits(v, b)+a-1 >= P:
            X += d+digits(X, b)
            n += 1
            v = v+digits(v, b)+a-1-P
            assert X == (i+1)*P-1-v
            counts["boundary"] += 1
        counts["cuts"] += 1


def translations(b, rng, counts):
    D, h = b-1, 8
    P, Q, R = b**h, b**(h-1), b**(h-2)
    alpha = (D & -D).bit_length()-1
    for _ in range(200):
        A = rng.randint(-3*b//2, 3*b//2)
        p = rng.randrange(b)
        j = rng.randrange(b)
        t = rng.randrange(Q-j*R)
        u = rng.randrange(P-p*Q)
        v = p*Q+u
        i = j*R+t
        assert digits(v, b)+A-digits(i, b) == digits(u, b)+A+p-j-digits(t, b)
        assert (v-i+A-u+t-A-p+j) % D == 0
        inc = 1+j+digits(t, b)-digits(i+1, b)
        assert inc >= 0 and inc % D == 0
        t = rng.randrange(Q-alpha)
        a = A+p-digits(alpha, b)
        if a > 2*b:
            a -= D
        loss = digits(v, b)+A-digits(t+alpha, b)-(digits(u, b)+a-digits(t, b))
        assert loss >= 0 and loss % D == 0
        counts["prefixes"] += 1


def residuals(counts):
    for i in range(1, 19):
        x = Fraction(i, 20)
        for j in range(i+1, 20):
            y = Fraction(j, 20)
            for t in range(81):
                tau = Fraction(t, 20)
                yp = y-tau
                xp = x-tau
                ya = max(y-tau, 0) if tau <= 1 else 1-tau
                xa = max(x-tau, 0) if tau <= 1 else 1-tau
                assert 0 < yp-xp == y-x < 1
                assert 0 < y-x <= ya-xp <= 1-x < 1
                assert 0 <= ya-xa <= y-x
                counts["separation"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(770)
    counts = Counter()
    for base in range(14, 45):
        P = base**3
        for A in (-base//2, base//5, base//2, base, base*3//2):
            for x in (0, P//4, P//2, P-1, rng.randrange(P)):
                exact_cells(base, 3, A, x, 4, counts)
        translations(base, rng, counts)
    for base in (10**32+1, 2**55, 2**90+1):
        translations(base, rng, counts)
    residuals(counts)
    print(dict(counts))
