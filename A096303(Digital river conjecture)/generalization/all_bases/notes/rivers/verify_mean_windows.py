"""Finite integer checks for MeanWindows."""
from collections import Counter
from random import Random

from verify_successive_rows import s


def order(t, b):
    assert t > 0
    r = 0
    while t % b == 0:
        t //= b
        r += 1
    return r


def nearest(num, den):
    assert den > 0
    return (2*num+den)//(2*den)


def window(b, p, d, length):
    B = 1
    while B <= 10*p*p:
        B *= b
    u, v = [(B+t-1)//t for t in (d, d+length)]
    z = [0]*p
    for j in range(1, p):
        r = j//d
        assert j*u//B == r and j*v//B == j//(d+length)
        z[j] = s(j*u, b)-s(j*v, b)-s(j*(u+B), b)+s(j*(v+B), b)
        val = (b-1)*(order(j+r, b)-order(r, b)) if r and j < r*(d+length) else 0
        assert z[j] == val
        assert z[j] == z[j//b] if j % b == 0 else True
    return z


def large(b, p, a, length, target, counts):
    factors = [0, nearest(target, length)]
    vals = [0]*p
    for q in range(1, (p-1)//a+1):
        if q > 1:
            factors.append(1-sum((1-(b-1)*order(r, b))*factors[q//r]
                                 for r in range(2, q+1) if q % r == 0))
        h = window(b, p, q*a, q*length)
        for j in range(q*a, p):
            vals[j] += factors[q]*h[j]
        for end in range(q*a+1, min(p, q*(a+length))+1):
            start = q*a
            expected = (end-start)*(factors[1] if q == 1 else 1)
            for r in range(1, q+1):
                if q % r == 0:
                    expected += factors[q//r]*(s(start+r-1, b)-s(end+r-1, b))
            assert sum(vals[start:end]) == expected
            counts["dilated sums"] += 1
    for j, val in enumerate(vals):
        if j//a == j//(a+length):
            assert val == 0


def cells(b, p, a, w, gen, counts):
    assert a % w == p % w == 0 and a*a > 2*p*w
    vals = [gen.randrange(-60, 80) for _ in range(p)]
    expected = 0
    for i in range(a, p, w):
        target = gen.randrange(-100, 101)
        expected += target*w
        h = window(b, p, i, w)
        diag = sum(h[i:i+w])
        z = nearest(expected-sum(vals[a:i+w]), diag)
        assert all(x == 0 for x in h[:i])
        for j in range(i, p):
            vals[j] += z*h[j]
        assert 2*abs(sum(vals[a:i+w])-expected) <= diag
        for k in range(i, p, w):
            r = k//i
            on = r*i <= k < r*(i+w)
            for j in range(k, k+w):
                assert (j//i > j//(i+w)) == on
            if on:
                step = 1-(b-1)*order(r, b)
                m = gen.randrange(1, w+1)
                assert sum(h[k:k+m]) == m*step+s(k+r-1, b)-s(k+m+r-1, b)
                counts["partial cells"] += 1
        counts["rounded prefixes"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, stats = Random(110), Counter()
    for base in (4, 5, 6, 10, 12, 21):
        for t in (3400, -1112):
            large(base, 1273, 157, 9, t, stats)
        cells(base, 1200, 400, 40, rng, stats)
    print(dict(stats))
