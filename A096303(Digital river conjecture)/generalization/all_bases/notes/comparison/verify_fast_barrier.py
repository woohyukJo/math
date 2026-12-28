"""Integer checks for FastBarrier, LastLowBit and AdjacentDigits.

The character estimate and the asymptotic cutoff do not follow from these tests.
"""

from math import gcd
from random import Random
from verify_middle_launches import s


def count_step(b, i, a, d, m):
    D = b-1
    x = b*i+b-a+d+D*m
    assert x >= 0
    k = (b-a+d-m)//b
    q = i+m+k
    assert q == x//b
    j, change = b, 0
    while j <= max(i, q):
        change += q//j-i//j
        j *= b
    next_m = m+2*d//D-k-change
    next_d = 2*d % D
    assert x+s(x, b)+a-s(i, b) == b*(i+1)+b-a+next_d+D*next_m
    return next_d, next_m


def ceilings():
    checks = 0
    for b in [1003, 1031, 9999, 10002]:
        D = b-1
        for k in list(range(100, 10000))+[b**n+x for n in range(1, 32) for x in [-2, 0, 5]]:
            K = D*k
            j, w = 1, 1
            while w*b < K:
                j += 1
                w *= b
            if 10*K <= 14*w:
                y = ((14*b+9)//10)*(w//b)
            elif K <= 2*w:
                y = 2*w
            else:
                mult = (K+w-1)//w
                y = mult*w if 10*mult <= 8*b else b*w
            assert K <= y and 2*y <= 3*K and 100*s(y, b) <= 85*b
            if j <= 6:
                assert 8*b+b//2 < K//10
            else:
                assert 30*b*D*(j+1) < K
            assert 20*(j+1) <= k
            checks += 1
    return checks


def recoveries(rng):
    checks = 0
    for b in [147, 211, 999, 1024, 1301]:
        D = b-1
        a = b//2+3
        for k in [2, 3, 7, 18, 100, 505]:
            B = 5*b**k
            C = B//b
            for _ in range(100):
                u = rng.randrange(1, min(8, C)+1)
                z = rng.randrange(0, k)
                y = B+z
                y1 = y+s(y, b)+a-s(C-u, b)
                v = D*(k-1)-2-a-z-s(z, b)-s(u-1, b)
                assert B-1-y1 == v
                y = y1
                for t in range(C-u+1, C):
                    if v < 0:
                        break
                    v += s(v, b)-D-a-s(C-1-t, b)
                    y += s(y, b)+a-s(t, b)
                    assert v == B-1-y
                if v >= 0:
                    first = D*k+a-2-v-s(v, b)
                    assert y+s(y, b)+a-s(C, b) == B+first
                    if first < 0:
                        x = B+first
                        assert x+s(x, b)+a-s(C+1, b) > B+2*b
                checks += 1
    return checks


def final_word(rng):
    count = 0
    for b in range(61, 200):
        D = b-1
        S = b**4
        a = D//2
        for _ in range(80):
            p = rng.randrange(1, D)
            if gcd(p, D) % (D & -D):
                continue
            prev = p*pow(2, b-1, D) % D
            end = p*pow(2, 2*b, D) % D
            if 4*prev <= 3*D or 100*end >= 48*D:
                continue
            d, m = p, -rng.randrange(0, 10)
            for i in range(S-2*b, S):
                assert m <= 0
                assert b*i+b-a+d+D*m < b*S
                d, m = count_step(b, i, a, d, m)
            assert d == end and m <= -1 and b-a+d+D*m < 0
            count += 1
    return count


def primes(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def cycle(x, m):
    points = set()
    while x not in points:
        points.add(x)
        x = 2*x % m
    return points


def signs():
    count = 0
    for b in range(4, 1200):
        D = b-1
        layer = D & -D
        if D == layer:
            continue
        rest = set(range(layer, D, layer))
        while rest:
            seq = cycle(min(rest), D)
            rest -= seq
            low = max(d for d in seq if 2*d < D)
            high = min(d for d in seq if D < 2*d)
            adjacent = high == low+1
            assert adjacent == (D % 2 == 1 and 1 in seq and D-1 in seq)
            if 1 in seq:
                orders = [len(cycle(1, p)) for p in primes(D)]
                vals = {a & -a for a in orders}
                assert (D-1 in seq) == (1 not in vals and len(vals) == 1)
                if adjacent:
                    assert 2**(len(orders)-1)*len(seq) <= D
            count += 1
    return count


def barrier(rng):
    checks = 0
    for b in range(90, 171):
        D = b-1
        A = b//2+3
        for _ in range(500):
            i = rng.randrange(5, b**4)
            d = rng.randrange(1, D)
            if 2*d == D:
                continue
            m = -rng.randrange(1, 3)
            _, m1 = count_step(b, i, A, d, m)
            assert m1 >= m
            checks += 1
    return checks


if __name__ == "__main__":
    random = Random(241)
    print("count barriers", barrier(random))
    print("deficit ceilings", ceilings())
    print("two-step recoveries", recoveries(random))
    print("final words with the selected pair", final_word(random))
    print("orbit and prime-power tests", signs())
