"""Finite identities for BoostedShift and successor counts for ImageLoss."""

from collections import Counter
from itertools import product
from random import Random

from verify_critical_passages import s


def signed(z, t, a, b, k):
    cost = s(z, b) if z >= 0 else (b-1)*k-1-s(-1-z, b)
    return z+cost+a-s(t, b)


def changes(b, rng, counts):
    D = b-1
    for _ in range(240):
        n = rng.randint(12, 27)
        B, R = b**n, b**(n-1)
        c = rng.randrange(-b//5, b//5+3)
        a, A = c+2, D+c+1
        y = rng.randrange(-B, B)
        z = y-B
        t = rng.randrange(R)
        out = signed(z, t, a, b, n+1)
        assert out+B == signed(y, t, A, b, n)
        r = -1-z
        assert -1-out == r+s(r, b)-2*D-c-1-s(R-1-t, b)
        counts["signed pivot and reversed deficit"] += 1
        m = rng.randint(2, 5)
        v = rng.randint(2, n-m-5)
        U = b**v
        I = sum(b**i for i in range(v+m, n-4))
        assert I < R//2 and I % (b**m*U) == 0
        L0 = b*(I-2*U)
        assert L0 > 0
        i = rng.randrange(U//b)
        for w in (0, b*U-1, b*U, 2*b*U-1, rng.randrange(2*b*U)):
            before = L0+w
            result = signed(before-B, I+i, a, b, n+1)+B
            assert result-L0 == w+s(w, b)+A+D*m-2-s(i, b)
            assert s(i, b) == s(b**3*i, b)
            counts["boosted cells"] += 1
        h = rng.randrange(b**(v+m+1))
        result = signed(b*I-1-h-B, I+i, a, b, n+1)+B
        assert b*I-1-result == h+s(h, b)+1-A-D*(m+2)-s(U//b-1-i, b)
        counts["smaller delay"] += 1


def final_words(b, rng, counts):
    D = b-1
    n, l, k = 16, 4, 6
    R, L, T, W = b**(n-1), b**l, b**k, b**(k+l+2)
    for eps in (0, 1):
        for _ in range(160):
            c = rng.randrange(-b//5, b//5+3)
            ae = 2*D+c+1+D*l-eps
            j = rng.randrange((b+1)*L)
            assert s(j, b) <= D*(l+1)
            r = j*T+rng.randrange(T)
            i = rng.randrange(T)
            t = R-(L-eps)*T+i
            out = -1-signed(-1-r, t, c+2, b, n+1)
            assert out == r+s(r, b)-ae-s(T-1-i, b)
            for pivot, coeff in ((W, c+1-eps), ((j+1)*T, ae-s(j, b))):
                v = pivot-1-r
                assert pivot-1-out == v+s(v, b)+coeff-s(i, b)
                counts["word complements"] += 1


def images(counts):
    # All partial endomaps on at most five symbols. A terminal transition
    # can be charged to the loss of rank after one more application.
    for m in range(1, 6):
        for f in product(range(-1, m), repeat=m):
            one = set(f)-{-1}
            two = {f[i] for i in one}-{-1}
            last = {i for i in one if f[i] == -1}
            assert len(last) <= len(one)-len(two)
            assert two <= one
            counts["partial functions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    rand = Random(57)
    for base in range(4, 45):
        changes(base, rand, tally)
        final_words(base, rand, tally)
    images(tally)
    print(dict(tally))
