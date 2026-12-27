"""Exact checks for DenseSites. The finite variance uses carries below one cutoff."""
from collections import Counter
from fractions import Fraction
from random import Random

from verify_local_targets import F, digits


def covariance(b, levels, stats):
    B = b**levels
    for gap in (1, b-1, b, B//6, B//2, B-1):
        hist = Counter()
        for x in range(B):
            z = x+gap
            v = sum(z//b**j-x//b**j-gap//b**j for j in range(1, levels+1))
            hist[v] += 1
            assert digits(z, b)-digits(x, b) == digits(gap, b)-(b-1)*v
        p = [Fraction(gap % (b**j), b**j) for j in range(1, levels+1)]
        var = sum(t*(1-t) for t in p)
        for j in range(levels):
            for h in range(j+1, levels):
                var += 2*p[j]*(1-p[j])/b**(h-j)
        assert sum(count*v*v for v, count in hist.items()) == B*(var+sum(p)**2)
        stats["variance identities"] += 1


def letters(b, gen, stats):
    D = b-1
    for _ in range(450):
        p = gen.randrange(2, 4)
        x = gen.randint(2, 180)
        G = 2*D*gen.randint(1, 7)
        lam = b**p+G//D
        B = b**lam
        a = gen.randint(3, 60)*D
        u0 = gen.randrange(4)*D
        u1 = gen.randrange(4)*D
        r = gen.randrange(0, 70)
        delta = gen.randint(0, D-1)
        bonus = (delta+r) % D
        # High digits from earlier parts are disjoint. Their constant
        # weight r has been reduced along with the drift correction.
        u = F(x, b)+bonus+u0
        mid = u+B-1-a
        direct = F(mid, b)+bonus-B+1+a+b**p-1+u1
        if u <= a:
            low = u+bonus-digits(a-u, b)+G-1+u1
            bit = 1
        else:
            low = u+bonus+1+digits(u-1-a, b)-1+u1
            bit = 0
        assert direct == b**(p+bit)+low
        stats["split with jitter"] += 1
        h = gen.randint(1, 50)
        for bit in range(2):
            w = b**(p+bit)+(b**(h+1)-b)*b**p
            assert digits(w, b) == 1+(1-bit)*D*h
            assert b**(p+bit)-(b**p-1) == 1+bit*D*b**p
            stats["equal weights"] += 1


def packets(gen, stats):
    for b in (7, 10, 16):
        D = b-1
        for r in (3, 5, 7):
            n = 1 << r
            # Reduced sizes for testing the branch formulas.
            B = b**4
            G = 2*D*b**9
            delta = gen.randrange(D)
            jitter = [gen.randrange(B)*D for _ in range(2*r+1)]
            for i in range(n):
                xs = [(i+1)*G+jitter[0]+k*D*1000 for k in range(15)]
                for j in range(r):
                    width = n >> j
                    a = (n-width//2)*G+G//2
                    w = (width//2)*G
                    bonus = (j+delta) % D
                    ys = []
                    for x in xs:
                        u = F(x, b)+bonus+jitter[2*j+1]
                        assert (u <= a) == (i % width < width//2)
                        val = u+bonus+jitter[2*j+2]-1
                        val += w-digits(a-u, b) if u <= a else 1+digits(u-1-a, b)
                        ys.append(val)
                        assert abs(val-(n-width//2+1+i%(width//2))*G) < G//4
                    xs = ys
                    stats["group updates"] += len(xs)
                xs = [x-(n-2)*G for x in xs]
                assert all(G < x < 4*G for x in xs)
                g = D*8192
                size = 1 << (8*G//g).bit_length()
                for x in xs:
                    if min(x % g, g-x % g) < g//4:
                        continue
                    key = x//g
                    assert 0 <= key < size
                    end = size*g
                    w = end//2
                    code = 0
                    y = x
                    j = r
                    while w >= g:
                        a = end-w
                        bonus = (delta+j) % D
                        u = F(y, b)+bonus
                        code = 2*code+int(u > a)
                        y = u+bonus-1
                        y += w-digits(a-u, b) if u <= a else 1+digits(u-1-a, b)
                        w //= 2
                        j += 1
                    assert code == key
                    stats["low bins"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(190)
    total = Counter()
    for base in (3, 4, 5, 8, 10):
        covariance(base, 4, total)
        letters(base, rng, total)
    packets(rng, total)
    print(dict(total))
