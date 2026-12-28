"""Local checks for JumpLifetime and the signed route of CriticalRowWindows."""
from collections import Counter
from random import Random

from verify_third_passage import digit_sum as s


def coordinates(b, rng, counts):
    D = b-1
    m = D//(D & -D)
    for _ in range(220):
        h = rng.randrange(8, 21)
        a = rng.randint(10*D, 50*D)
        A, B = (b+2)//3, (3*b+7)//8
        c = rng.randint(1-B, A)
        f = b-A+c
        u = (a-1+c)//D
        g = (rng.randrange(1, D+4)+a-u*D+c+D-1)//D
        P, N = b**h, b**(h+u)
        d = P-D*h-c
        assert f >= 3 and 1 <= a-u*D+c <= D
        for p, l in ((h-g, h+u), (h+1, h+u+1+g)):
            bound, clock = b**p, b**l
            x = rng.randrange(bound)
            for delta in (1, 2, rng.randrange(1, 2*N//b)):
                t = clock-delta
                z = bound-1-x
                new = x+s(x, b)+c-s(t, b)
                assert bound-1-new == z+s(z, b)+D*(l-p)-c-s(delta-1, b)
                counts["reflected suffix"] += 1
        for j0, width in [(0, f*(P//b)), (N//(b*b), (f-1)*(P//b))]:
            y, t = rng.randrange(width), rng.randrange(width)
            w, i = width-1-y, j0+t
            yp = y+s(y, b)+s(i, b)-D*h-c
            assert width-1-yp == w+s(w, b)+A-s(t, b)
            counts["width"] += 1
        for i in (1, rng.randrange(1, N), N-1):
            for v in (0, P-1, rng.randrange(P)):
                x = i*P-1-v
                v1 = v+s(v, b)+c-s(i-1, b)
                hold = int(v1 >= P)
                assert x+s(x, b)+d == (i+1-hold)*P-1-(v1-hold*P)
                assert (x+d+v-(i-1)+c-1) % D == 0
                assert (v1-hold*P-i+hold+c-1+2*(x+d)) % D == 0
                if m > 1:
                    corrected = (x+d)*pow(2, hold-i, m) % m
                    after = (x+s(x, b)+2*d)*pow(2, -(i+1-hold), m) % m
                    assert corrected == after
                counts["hold" if hold else "advance"] += 1


def lifetime_counts(rng, counts):
    for H in (32, 180, 350, 4000):
        shifts = sorted(rng.randrange(0, H//3+1) for _ in range(H))
        gaps = [rng.randint(2, 7) for _ in range(H)]
        left = [H+i+u for i, u in enumerate(shifts)]
        assert all(a < b for a, b in zip(left, left[1:]))
        freq = Counter()
        for origin, g in zip(left, gaps):
            for exponent in range(origin, origin+g+2):
                freq[exponent] += 1
        assert max(freq.values()) <= max(gaps)+2
        counts["overlap"] += len(freq)
        for w in (12, H//2):
            for first in range(H, 2*H, max(1, w//4)):
                q = first-w//2
                for h in range(first, min(2*H, first+w//4)):
                    assert h-w < q and h-w//4 > q
                    counts["common power"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(258), Counter()
    for base in range(11, 45):
        coordinates(base, rng, counts)
    lifetime_counts(rng, counts)
    print(dict(counts))
