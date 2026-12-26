"""Check the short equalities behind TypicalLaunches, without density sampling."""

from collections import Counter
from random import Random
from math import isqrt

from verify_critical_passages import s


def F(x, b):
    return x+s(x, b)


def signed(x, t, order_x, order_t, c, b):
    def digit(z, k):
        return s(z, b) if z >= 0 else (b-1)*k-1-s(-1-z, b)
    return x+digit(x, order_x)-digit(t, order_t)+c


def short_transfer(b, rng, counts):
    D = b-1
    for _ in range(200):
        c = rng.randrange(-b//5, b//5+2)
        n = rng.randrange(1000, 4000)
        w, tau = rng.randrange(b), rng.randint(1, 12)
        for diff in (0, 2):
            X = D*n
            z = w
            for i in range(-tau, 2):
                z = signed(z, i, n, n-diff, c, b)
                if i == -tau:
                    v = X-D*diff-2-c-F(w, b)-s(tau-1, b)
                elif i < 0:
                    v = F(v, b)-D*diff-c-s(-1-i, b)
                if i < 0:
                    assert -1-z == v > 0
                elif i == 0:
                    r = F(v, b)-X+1-c
                    assert -1-z == r
                elif r >= 0:
                    assert X+c-3-F(r, b) == z
                    counts["ordinary" if diff == 0 else "after boost"] += 1
                if diff == 2:
                    R = b**10
                    assert s(R+i, b) == 1+(s(i, b) if i >= 0
                                          else D*10-1-s(-1-i, b))


def outputs(x, a, b):
    seq = [x+a[0]]
    for c in a[1:]:
        seq.append(F(seq[-1], b)+c)
    r = seq[-1]-x+1
    return seq, r, x-r-s(max(r, 0), b)


def locality(b, rng, counts):
    D = b-1
    for _ in range(400):
        j = rng.randrange(3, 8)
        a = [rng.randint(-3, 5) for _ in range(rng.randint(2, 7))]
        q = len(a)-1
        B = b**j
        x = rng.randrange(B**3, B**5)
        seq, r, y = outputs(x, a, b)
        boundary = lambda z: min(z % B, (-z) % B)
        if min(boundary(z) for z in seq[:-1]) <= isqrt(B)+q*D*j:
            continue
        if boundary(r) <= q*D*j:
            continue
        for d in (-isqrt(B), -D, 1, D, isqrt(B)):
            seq1, r1, y1 = outputs(x+d, a, b)
            assert abs(r1-r) <= q*D*j
            assert abs(seq1[-1]-seq[-1]-d) <= q*D*j
            assert abs(y1-y-d) <= (q+1)*D*j
            counts["local variation"] += 1


def fixed_shift_switches(b, rng, counts):
    # LowDigits uses a common drift and nonnegative deterministic corrections.
    D = b-1
    for steps in (3, 6, 10):
        M = 1
        while M < 8*(steps+1)**2:
            M *= b
        W = b**8
        B = b**2
        for k in range(steps-1):
            for _ in range(12):
                c = rng.randrange(2*steps, 3*steps)
                g = rng.randrange(steps)
                x0, drift = rng.randrange(W), rng.randrange(W)+W*c
                tail = b*b*M*W*rng.randrange(1, 12)
                add = [rng.randrange(10) for _ in range(steps)]
                runs = []
                for V in (b-1, b*(b-1)):
                    a = M*(V+1)-k*c+g
                    x = tail+W*a+x0
                    values = [x]
                    for i in range(k+1):
                        x = F(x, b)+drift+add[i]
                        values.append(x)
                    runs.append(values)
                left, right = runs
                assert all((x-y) % B == 0 for x, y in zip(left[:-1], right[:-1]))
                assert all(s(x, b) == s(y, b) for x, y in zip(left[:k], right[:k]))
                assert s(right[k], b)-s(left[k], b) == D
                assert (right[-1]-left[-1]) % B == D
                counts["fixed correction switches"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rand = Random(59)
    stats = Counter()
    for base in range(4, 32):
        short_transfer(base, rand, stats)
        locality(base, rand, stats)
        fixed_shift_switches(base, rand, stats)
    for criterion in ("ordinary", "after boost", "local variation"):
        assert stats[criterion] > 100
    print(dict(stats))
