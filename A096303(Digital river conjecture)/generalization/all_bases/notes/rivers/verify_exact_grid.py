"""Integer checks for ExactGrid. No large-order threshold is inferred."""
from collections import Counter
from math import gcd
from random import Random

from verify_repeated_cells import ext
from verify_split_rows import digits


def coordinates(gen, counts):
    for b in (8, 11, 28, 51, 102, 251):
        D = b-1
        for _ in range(240):
            B = b**gen.randrange(3, 20)
            V, W = B//b, B//(b*b)
            c = gen.randrange(-b, b)
            v = gen.randrange(1, b//3+1)
            C = c+v
            j = gen.randrange(2, b//2+1)
            q = j+1+v
            T = (q-2)*V
            y = gen.randrange(B)
            t = gen.randrange(V)
            assert (C+j-digits(T-V+t, b)
                    == c+2-digits(t, b))
            assert C+j-digits(T+t, b) == c+1-digits(t, b)
            assert (ext(B+y, B, b)+C+j-digits(T+3*W, b)
                    == digits(y, b)+c-1)
            p = gen.randrange(-(B-1), B)
            u = gen.randrange((b-q+1)*V)
            assert (ext(B+p, B, b)+C+j-digits((q-1)*V+u, b)
                    == ext(p, B, b)+c+1-digits(u, b))
            # A stable phase at the high cut recovers the original one.
            odd = D//(D & -D)
            phi = gen.randrange(odd)*(D//odd)
            a = gen.randrange(1, b-q+2)
            tag = pow(2, (q+a-2)*V, D)*phi % D
            assert (pow(2, -(q+a-2)*V, odd)*tag-phi) % odd == 0
            assert tag % (D//odd) == 0
            counts["translated coefficients and phases"] += 1


def rotations(gen, counts):
    for b in range(3, 200):
        D = b-1
        m = D//(D & -D)
        for divisor in range(3, m+1, 2):
            if m % divisor:
                continue
            ell, x = 1, 2
            while x % divisor != 1:
                ell += 1
                x = 2*x % divisor
            stride = b**(ell+2)
            u = ell//gcd(ell, stride)
            assert 2*u < b
            assert gcd(u, b) == 1
            j = gen.randrange(ell)
            assert len({(j+i*stride) % ell for i in range(u)}) == u
            assert all(gcd(ell, stride//e) == ell//u
                       for e in (1, b, b*b))
            counts["rotation orbits"] += 1


def lost_components(gen, counts):
    for _ in range(2000):
        u = gen.randint(1, 120)
        h = gen.randint(2, 30)
        stride = gen.choice([a for a in range(1, u+1) if gcd(a, u) == 1])
        # Terminating components charge disjoint vertices. Extra cycles
        # with no terminating record do not enter the charge.
        chains = [gen.randint(1, 3*h) for _ in range(gen.randint(1, 14))]
        phases = [gen.randrange(u) for length in chains if length >= h]
        loss = sum(min(length, h) for length in chains)
        r = gen.randint(1, 8)
        peak = 0
        for j in range(9):
            left = gen.randint(1, 200)
            possible = {(phi-(a+j)*stride) % u for phi in phases
                        for a in range(left, left+r)}
            peak = max(peak, len(possible))
        assert h*peak <= r*loss
        counts["charges over varying intervals"] += 1


def projection(gen, counts):
    for _ in range(1600):
        n = gen.randint(2, 50)
        grid = {0, n-1}
        # The parent projects all its selected values and covers both
        # child endpoint images. The future may identify child outputs.
        used = grid | {i for i in range(n) if gen.randint(0, 1)}
        child = [gen.randrange(n) for i in range(n)]
        future = [gen.randrange(n) for i in range(n)]
        old = set(child)-{child[i] for i in grid}
        new = {future[child[i]] for i in used}-{future[child[i]] for i in grid}
        assert new <= {future[i] for i in old} and len(new) <= len(old)
        counts["endpoint image descent"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(168)
    total = Counter()
    for test in (coordinates, rotations, lost_components, projection):
        test(rng, total)
    print(dict(total))
