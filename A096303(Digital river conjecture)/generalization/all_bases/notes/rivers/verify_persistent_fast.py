"""Coordinate and counting checks for PersistentFastLoss.

These finite tests do not establish a starting base for the theorem.
"""

from random import Random

from verify_inner_rows import digit_sum as s


def projections(b, rng):
    d, g, n = b-1, b//2, 5
    B, T = b**n, b**(n-1)
    total = 0
    for _ in range(500):
        low = rng.randint((28*b+99)//100, 72*b//100)
        for index in [low-1, low]:
            x = rng.randrange((b-index+1)*B)
            t = rng.randrange((b-index)*T)
            X, clock = (index-1)*B+x, index*T+t
            assert s(X, b)+g+1-s(clock, b) == s(x, b)+g-s(t, b)
            assert (X-clock+g-(x-t+g-1)) % d == 0
        x, t = rng.randrange(B), rng.randrange(T)
        X, clock = (low-2)*B+x, (low-2)*T+t
        assert s(X, b)+g+1-s(clock, b) == s(x, b)+g+1-s(t, b)
        assert (X-clock-x+t) % d == 0
        for j in range(5):
            pivot = B+j*T
            prefix = (410+8*j)*b//1000
            pos = rng.randrange(-T, T)
            z = rng.randrange(T-prefix*(T//b))
            size = T if j else B
            assert s(pivot+pos, b) == 1+j+s(pos % size, b)+pos//size
            assert s(prefix*(T//b)+z, b) == prefix+s(z, b)
            coeff = g+1+j-prefix
            assert (pivot+pos-prefix*(T//b)-z+g-1-(pos-z+coeff-1)) % d == 0
            if pos < 0:
                deficit = -1-pos
                t1 = rng.randrange(T)
                y = pivot+pos
                yp = y+s(y, b)+g-s(t1, b)
                rev = (n-1)*d-s(pivot-1, b)-g
                assert pivot-1-yp == deficit+s(deficit, b)+rev-s(T-1-t1, b)
        total += 1
    return total


def intervals(b, h):
    d, m = b-1, b**h
    count = 0
    stop = 0
    for k in range((30*b+99)//100, 31*b//100+1):
        base = d*h+k+k*m
        first = (base-9*m//1000+d-1)//d
        last = (base-(8*m+999)//1000)//d
        assert stop < first <= last
        assert 29*m <= 100*first <= 100*last <= 32*m
        midpoint = (first+last)//2
        upper = first+(3*(last-first)+3)//4
        assert midpoint <= upper-1
        assert first-1 <= midpoint-1 <= upper-2
        count += midpoint-first+1
        stop = last
    assert 10**6*count >= m
    assert (b//100)*count*10**10 > 4*b*m
    return count


def margins():
    checks = 0
    for b in [10000, 25393, 10**6, 10**8]:
        for g in [495*b//1000, (505*b+999)//1000]:
            for j in range(5):
                prefix = (410+8*j)*b//1000
                a = g+1+j-prefix
                assert 4*b <= 100*a <= 11*b
                assert 1000*(prefix+1)+4*b < (418+8*j)*b
                assert g+62*b//100 <= 2*b
                assert 100*(g+1-62*b//100) < -10*b
                checks += 1
        assert 100*(b-62*b//100+1) < 39*b
    return checks


if __name__ == "__main__":
    random = Random(235)
    print("projection and signed shifts", sum(projections(b, random) for b in [107, 197, 315, 521, 1123]))
    print("combined lengths of lower halves", [intervals(b, 4) for b in [1001, 4096, 29989, 104729]])
    print("trigger margins", margins())
