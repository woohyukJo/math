"""Integer checks for ThreeCrossings, FastTransfer and FullFastIntervals.

All numerical orders are samples for identities or inequalities only.
"""

from math import gcd
from random import Random

from verify_inner_rows import digit_sum as s


def bands(b, h, rng):
    d, m, q = b-1, b**h, b**(h-1)
    k0, k1 = (84*b+99)//100, 85*b//100
    j0, j1 = (83*b+9999)//10000, 87*b//10000
    assert 1000*(k1-k0+1) >= 9*b
    assert 10000*(j1-j0+1) >= 3*b
    total = (k1-k0+1)*(j1-j0+1)*((q//1000-1)//d-1)
    assert 10**10*total >= 2*m
    count = 0
    for _ in range(3000):
        k, j = rng.randint(k0, k1), rng.randint(j0, j1)
        base = d*h+k+k*m
        z = j*q
        low = base-z+(q+999)//1000
        high = base-z+2*q//1000
        n = rng.randint((low+d-1)//d, high//d)
        x = d*n+z-base
        L = z-x
        assert 83*m <= 100*n <= 86*m
        assert q <= 1000*x <= 2*q and (j-x-2*k) % d == 0
        assert 8*m <= 1000*L <= 9*m and L == base-d*n
        g = rng.randint((498*b+999)//1000, 502*b//1000)
        cap = g+b-k
        assert 100*(cap-k+3+j) < -10*b
        tuned = cap+j-1+b-4*b//100-k-2
        assert 72*b <= 100*tuned <= 85*b
        v = q//b
        pivot = z-4*b//100*v
        for w in [pivot-1, pivot, z-1, z, z+1]:
            if w < z:
                a = w-pivot
                extra = s(a % v, b)+a//v if a < 0 else s(a, b)
                assert s(w, b) == s(pivot, b)+extra
            if abs(w-z) < q:
                assert s(w, b) == j+s((w-z) % q, b)+(w-z)//q
        W = z+rng.randint(-d*h, d*h)
        f = W+s(W, b)
        end = f-L+g
        pi = W-k+g-1
        assert end == x+(f-z+g)
        assert (end+g-2-2*pi) % d == 0
        assert 3*(q//b) <= end <= q//100
        assert W-k*m+d*n-s(k*m-1-W, b)+g-1 == end
        count += 1
    return count


def margins():
    count = 0
    for b in [100001, 1000000, 13680341, 10**10]:
        for a, c, hits, late in [(84, 85, 1, 81), (30, 31, 3, 88)]:
            for k in [(a*b+99)//100, c*b//100]:
                for g in [(498*b+999)//1000, 502*b//1000]:
                    for j in [0, b//200]:
                        cap = g+b-k+j
                        q = cap-g
                        assert k+q == b+j
                        assert 100*(hits*k-q) >= 17*b
                        assert 100*(b-hits*k) >= 6*b
                        assert 100*(hits*(k-3)-b//100-5) > late*b
                        assert hits*k+b//50+3*hits+3 < b
                        assert 100*(cap-(hits-1)*k-b//50-3*hits) > 53*b
                        if hits == 3:
                            assert 118*b <= 100*cap <= 122*b
                            for i in range(5):
                                y = cap+i-(94+i)*b//100
                                assert 19*b <= 100*y <= 30*b
                        else:
                            assert 64*b <= 100*cap <= 68*b
                        count += 1
    return count


def small_angles():
    count = 0
    for b in range(3, 125):
        for u in range(2, b):
            if gcd(b, u) > 1:
                continue
            group, z = set(), 1
            while z not in group:
                group.add(z)
                z = z*b % u
            size = len(group)
            for i in range(1, u):
                hits = 0
                for z in group:
                    a = z*i % u
                    hits += 8*min(a, u-a) <= size
                assert 4*hits <= size
                count += 1
            seed, active = {0}, set()
            for _ in range(u):
                active = {(x-1) % u for x in active | seed}
            assert len(active) == u
    return count


def tags():
    count = 0
    for b in range(1000, 4001, 7):
        d = b-1
        for g in [(495*b+999)//1000, 505*b//1000]:
            for tag in [(56*d+99)//100, 65*d//100]:
                v = (g-1-tag) % d
                assert v < b and min(v+s(v, b), v+d) > d+g-1
                count += 1
    return count


def signed_transfer(b, rng):
    d = b-1
    count = 0
    for n in range(3, 8):
        p, t = b**n, b**(n-1)
        g = b//2
        for _ in range(100):
            lead = rng.randrange(1, 6)
            w = rng.randrange(0, b//4)
            height = p+w
            direct = height+s(height, b)+g-s(t-lead, b)
            v = d*n-d-2-g-w-s(w, b)-s(lead-1, b)
            assert direct == p-1-v
            for i in range(lead-2, -1, -1):
                if not 0 <= v < p:
                    break
                direct += s(direct, b)+g-s(t-1-i, b)
                v += s(v, b)-d-g-s(i, b)
                assert direct == p-1-v
            x, i = rng.randrange(p), rng.randrange(t)
            assert s(p+x, b)+g-s(t+i, b) == s(x, b)+g-s(i, b)
            count += 1
    return count


if __name__ == "__main__":
    rand = Random(234)
    print("crossing margins", margins())
    print("height selection and clock one", sum(bands(b, 4, rand) for b in [100021, 311113, 10**6]))
    print("character and rotation cases", small_angles())
    print("predecessors of a zero lead", tags())
    print("signed transfers", sum(signed_transfer(b, rand) for b in range(20, 161)))
