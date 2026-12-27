"""Finite identities for simultaneous releases and nested matched cuts."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_record_separation import ds, signed


def releases(gen, stats):
    for b in (4, 7, 9, 14, 89):
        D = b-1
        a = b//9
        for _ in range(400):
            j = gen.randrange(50000, 500000)
            H = D*j
            positions = []
            for k in gen.sample(range(1, 85), 2):
                e = k*H+gen.randint(H//20, H//10)
                z = -1-e
                now = 0
                while z < 0:
                    z += H+a-1-ds(-1-z, b)-ds(now, b)
                    now += 1
                assert now == k+1
                positions.append((z, now))
            t = max(n for z, n in positions)
            for z, i in positions:
                while i < t:
                    z += ds(z, b)+a-ds(i, b)
                    i += 1
                assert 4*H//5 <= z <= H
            stats["common releases"] += 1


def rectangle(gen, stats):
    for _ in range(40):
        N = gen.randrange(170, 430)
        A, B = gen.randint(1, 35), gen.randint(1, 35)
        x0, x1 = F(1, 3), F(2, 3)
        lo, hi = F(1, 32), F(1, 4)
        ends = {x0, x1}
        for a in (A, B):
            for k in range(3*a+1):
                for d in (lo, hi):
                    x = a/(k+d)
                    if x0 < x < x1:
                        ends.add(x)
        def inside(x):
            return all(lo < v-int(v) < hi for v in (A/x, B/x))
        bounds = sorted(ends)
        length = sum(y-x for x, y in zip(bounds, bounds[1:]) if inside((x+y)/2))
        total = sum(inside(F(j, N)) for j in range(1, N) if x0 < F(j, N) < x1)
        assert abs(total-N*length) <= 2*len(ends)
        stats["pairs of moving fractions"] += 1


def aligned(gen, stats):
    for b in (5, 8, 10, 19):
        D = b-1
        for _ in range(600):
            n = gen.randint(4, 30)
            B = b**n
            j = gen.randint(n+1, n+10)
            Y = gen.randint(1, b**3)*b**j
            U = Y-B
            assert U//B % b != 0
            z, t = gen.randrange(-B, B), gen.randrange(-B, B)
            assert ds(U+z, b)-ds(U+t, b) == signed(z, b, n)-signed(t, b, n)
            assert (Y-b**n) % b**n == 0
            v = gen.randrange(1, b)
            assert v*b**j+B > v*b**j and (v*b**j+B)//B % b != 0
            stats["exact pivot and subcut"] += 1
            tau, w, a = gen.randint(1, 18), gen.randrange(b), gen.randint(-b, b)
            H = D*gen.randrange(100000, 200000)
            # Signed calculations at negative clocks using the actual order.
            order = H//D
            z = w
            for i in range(-tau, 2):
                digit = ds(z, b) if z >= 0 else H-1-ds(-1-z, b)
                cost = ds(i, b) if i >= 0 else H-1-ds(-1-i, b)
                z += digit+a-cost
            v0 = H-2-a-w-ds(w, b)-ds(tau-1, b)
            for i in range(tau-2, -1, -1):
                v0 += ds(v0, b)-a-ds(i, b)
            r = v0+ds(v0, b)-H+1-a
            if r >= 0:
                assert z == H+a-3-r-ds(r, b)
                stats["early launches"] += 1
            e = gen.randrange(b**2)
            assert -1-e+D*order-1-ds(e, b)+a == H+a-2-e-ds(e, b)
            stats["miss launches"] += 1


def nested(gen, stats):
    for _ in range(1000):
        size = gen.randint(2, 50)
        V = set(range(size))
        strict = 0
        for _ in range(20):
            images = {gen.randrange(size) for x in V}
            small = V & images
            if small != V:
                strict += 1
            else:
                assert len(images) == len(V) and images == V
                stats["permutations"] += 1
            V = small
        assert strict <= size
        stats["nested families"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(148), Counter()
    releases(rng, counts)
    rectangle(rng, counts)
    aligned(rng, counts)
    nested(rng, counts)
    print(dict(counts))
