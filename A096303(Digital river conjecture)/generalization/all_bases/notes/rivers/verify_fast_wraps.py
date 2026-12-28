"""Exact coordinate and counting checks for FastWraps and ShortHorizons.

No sample here is a test of the unspecified asymptotic base cutoff.
"""

from collections import Counter
from math import gcd
from random import Random

from verify_inner_rows import digit_sum as s


def signed(z, p, b):
    assert -p <= z < p
    return s(z % p, b) + z // p


def phase_check(x, t, a, y, u, d, b):
    assert (x - t + a - y + u - d) % (b - 1) == 0


def step(w, t, a, k, b, h, lam):
    m, d = b**h, b-1
    y = k*m
    assert w >= -m
    if w < 0:
        return w+d*h-1-s(-1-w, b)+a-s(t, b)
    if w < y:
        return w+s(w, b)+a-s(t, b)
    return w-y+s(w-y, b)+a-lam-s(t, b)


def outer_rule(b, rng):
    d, h = b-1, 1
    k = (4*b)//5
    m, y = b**h, k*b**h
    count = 0
    for delta in [0, 1, 3]:
        r = h+(y+k+d-1)//d+delta
        p = b**r
        lam = d*(r-h)-k-y
        assert lam >= 0 and (lam+2*k) % d == 0
        top, bot = 54*b//100, (52*b+99)//100
        c = -b//32
        for j, a in [(0, c-1), (1, c+1), (1, c+1-d), (2, c+1-2*d)]:
            rem = top+k-a-d*j-b//25
            high, low = divmod(rem, d)
            v = b//25 + b*low + b*b*(b**high-1)
            assert s(v, b) == top+k-a-d*j
            first = b**(r-j-h)-1-v
            assert first > 0 and top-bot <= v % b
            for cap in range(top, bot-1, -1):
                u = first+top-cap
                assert d*(r-h)-k+a-s(u, b) == cap
                for i in [0, 1, m-1, rng.randrange(m)]:
                    t = u*m+i
                    assert 0 <= t < p//b**j
                    for w in [-m, -m+1, -1, 0, 1, y-1, y, y+2*d*h,
                              rng.randrange(0, y)]:
                        z = w-y
                        phase_check(z, t, a, w, i, cap, b)
                        zp = z+(signed(z, p, b) if z >= 0 else
                                d*r-1-s(-1-z, b))+a-s(t, b)
                        wp = step(w, i, cap, k, b, h, lam)
                        assert wp == y+zp
                        assert (wp-i-1+cap-1-2*(w-i+cap-1)) % d == 0
                        if i == m-1:
                            phase_check(wp, m, cap, wp, 0, cap-1, b)
                        count += 1
    return count


def last_record(b, rng):
    h = 3
    m, q, d = b**h, b**(h-1), b-1
    g = b//2
    count = 0
    for _ in range(1200):
        k = rng.randrange((76*b+99)//100, 86*b//100+1)
        a = rng.randrange((52*b+99)//100, 54*b//100+1)
        j = a-g
        l = k-j+rng.randrange(-b//100, b//100+1)
        xcut = j+l-2
        assert 0 < xcut < b
        assert k+j < b
        assert j-4 > 0
        t = rng.randrange((b-xcut)*q)
        w = rng.randrange((k-l+2)*m)
        w0, t0 = w+(l-2)*m, t+xcut*q
        assert w0 < k*m and t0 < m
        phase_check(w0, t0, a, w, t, g, b)
        assert s(w0, b)+a-s(t0, b) == s(w, b)+g-s(t, b)
        for j0 in [j, j-1]:
            v = rng.randrange(k*m)
            phase_check(v, t0, a, v, t0-j0*q, a-j0, b)
            assert s(t0, b) == j0+s(t0-j0*q, b)
        pivot = k-j+4
        v = rng.randrange(-m, m)
        assert s(pivot*m+v, b)+a == signed(v, m, b)+g+k+4
        assert (xcut*q+(b-xcut)*q) == m
        assert (k-j+1)-(l-2) == k-xcut+1
        count += 1
    return count


def tags():
    count = 0
    for b in (501, 762, 1474, 3048, 4001):
        caps = list(range((52*b+99)//100, 54*b//100+1))
        for ell in range(1, b, 3):
            u = ell
            while gcd(u, b) > 1:
                u //= gcd(u, b)
            m, q = pow(b, 21, ell), pow(b, 20, ell)
            assert ell//gcd(ell, m) == u
            # For a given tag, overcount by allowing all nine durations.
            hits = Counter((x*q-a*m) % ell for x in range(9) for a in caps)
            assert max(hits.values()) <= 9*((len(caps)+u-1)//u)
            count += 1
    for n in range(1, 20000):
        assert ((n+7)//8)*(1+1/16) <= 1+n/4
        if n-5 <= 1+n/4:
            assert n <= 8
    return count


def short_cut(b, rng):
    r = 5
    p, q = b**r, b**(r-1)
    c, g = -b//33, b//2
    j, j0 = g-c, b//100+2
    count = 0
    for _ in range(1000):
        v = rng.randrange((j+1)*q, (b-j0-1)*q+1)
        for digit in [j, j+1]:
            assert s(v, b)+c == s(v-digit*q, b)+c+digit
        z = rng.randrange(-p, p)
        assert s(p+z, b)+c == signed(z, p, b)+c+1
        for shift in [j0*q//b, q]:
            t = rng.randrange(shift, q if shift < q else p)
            assert s(t, b) == s(shift, b)+s(t-shift, b)
            phase_check(p+z, t, c, z, t-shift, c+1-s(shift, b), b)
        count += 1
    return count


if __name__ == "__main__":
    rng = Random(224)
    bases = [223, 256, 373, 418, 523, 641]
    print("outer signed clock", sum(outer_rule(b, rng) for b in bases))
    print("last high records", sum(last_record(b, rng) for b in bases))
    print("orbit and duration counts", tags())
    print("upper launch and short cut", sum(short_cut(b, rng) for b in bases))
