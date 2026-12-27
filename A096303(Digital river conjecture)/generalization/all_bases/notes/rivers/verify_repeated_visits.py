"""Integer tests for RepeatedVisits. No asymptotic rank is computed."""
from collections import Counter
from math import gcd
from random import Random


def indices(gen, stats):
    for k in range(1, 31):
        for _ in range(350):
            j = gen.randrange(100, 4000)
            i = gen.randrange(5, j)
            p = j-i
            r = gen.randrange(15000)
            e = gen.randrange(2)
            a = j+r+k*i-e
            assert (k+1)*j == a+k*p+e-r
            bottom = r-gen.randrange(3)
            values = {a+k*p+e2-r2 for r2 in range(bottom, bottom+3)
                      for e2 in (0, 1)}
            js = {x//(k+1) for x in values if x % (k+1) == 0}
            assert len(js) <= 2 and j in js
            stats["recovery"] += 1


def strings(gen, stats):
    for _ in range(2700):
        u = gen.randint(1, 105)
        b = gen.randint(3, 300)
        while gcd(b, u) != 1:
            b += 1
        V = b**gen.randrange(1, 14)
        B = b*V
        j = gen.randrange(30, 1400)
        start = gen.randrange(u)
        end = (start+(u+1)*B) % u
        pairs = {}
        for t in range(u+1):
            i = gen.randrange(j)
            phase = (start+t*B) % u
            cut = (phase+i*V) % u
            tag = (cut+(j-i)*V) % u
            assert tag == (start+t*B+j*V) % u
            assert (tag+(u+1-t)*B-j*V) % u == end
            if t < u:
                assert tag not in pairs
                pairs[tag] = u+1-t
        assert len(pairs) == u
        for tag, distance in pairs.items():
            base = (end+j*V-tag)*pow(B, -1, u)
            assert distance == 2+(base-2) % u
        stats["phase and length"] += 1


def bounds(gen, stats):
    for _ in range(2100):
        u, t = gen.randint(1, 100), gen.randint(5, 185)
        f = gen.randint(1, 38)
        M = Counter()
        for _ in range(f):
            a = gen.randrange(u)
            M.update((a+j) % u for j in range(t))
        n = [gen.randrange(1, 4) for i in range(u)]
        for i in range(u):
            den = 6*n[(i+1) % u]
            n[i] = max(n[i], (M[i]+den-1)//den)
        assert sum(M.values()) == t*f
        assert max(M.values()) <= f*((t+u-1)//u)
        assert all(M[i] <= 6*n[i]*n[(i+1) % u] for i in range(u))
        assert t*min(t, u)*f <= 12*sum(n)**2
        h = min(2*n[i]*n[(i+1) % u] for i in range(u))
        assert u*u*h <= 2*sum(n)**2
        stats["two counting bounds"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    rng = Random(175)
    for test in (indices, strings, bounds):
        test(rng, counts)
    print(dict(counts))
