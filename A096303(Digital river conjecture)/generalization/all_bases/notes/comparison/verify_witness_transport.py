"""WitnessTransport: little arithmetic checks, without evaluating its huge targets."""

from collections import Counter
from math import gcd
from random import Random

from verify_critical_passages import s


def digits(b, ell, stats):
    g = 1
    t = ell
    while (p := gcd(b, t)) > 1:
        g *= p
        t //= p
    assert gcd(g, b) == gcd(ell, b)
    seen = set()
    for v in range(g):
        r, x = g, v
        q, u, bound = 0, 1, 0
        while r > 1:
            d = gcd(b, r)
            assert d >= 2
            digit = x % d
            q += u*digit
            u *= b
            bound += d-1
            r //= d
            x = ((x-digit)//d*pow(b//d, -1, r)) % r
        assert q % g == v and s(q, b) <= bound
        assert q < b**(b-1).bit_length()
        assert bound <= (gcd(ell, b)-1)*(b-1).bit_length()
        seen.add(q)
        stats["costed rotations"] += 1
    assert len(seen) == g


def delayed(b, rng, stats):
    D = b-1
    W = b*b+b**(b+3)
    for l in range((b-1).bit_length()+1):
        k = W//(100*D*b**l)
        K = D*k
        R = b**(b+2-l)
        Y = ((K+R-1)//R+2)*R
        assert (b**l-1)*(D*(k+1)+b) <= W//20
        assert 4*K < W and Y > K
        assert s(Y, b) <= b//50
        assert 2*b*max(2*W, 2*K) <= 500*b**(l+1)*K
        stats["matched radii"] += 1
        for _ in range(20):
            q = rng.randrange(b**l)
            t = rng.randrange(b**10)
            x = rng.randrange(b**9)
            a = rng.randrange(-b, b)
            assert x+s(x, b)+a-s(t, b) <= x+s(x, b)+a+s(q, b)-s(t+q, b)
            assert (x-t+a-1) % D == (x-(t+q)+a+s(q, b)-1) % D
            stats["time shifts"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    rand = Random(64)
    for b in range(3, 190):
        for ell in range(1, b):
            digits(b, ell, tally)
    for b in range(400, 850, 3):
        delayed(b, rand, tally)
    print(dict(tally))
