"""Check early signed updates and discretization of the release law."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_record_separation import ds


def release(b, gen, stats):
    D = b-1
    for _ in range(600):
        j = gen.randrange(2000, 200000)
        H = D*j
        k = gen.randint(1, 45)
        a = gen.randint(-b, b)
        e = H*k-gen.randrange(H//5, 4*H//5)
        assert 1+e//H == k
        for E in (e, e+gen.randint(-H//40, H//40)):
            z = -1-E
            err = 0
            for t in range(k):
                assert z < 0
                step = a-1-ds(-1-z, b)-ds(t, b)
                z += H+step
                err += step
                assert z == -1-E+(t+1)*H+err
                stats["negative inputs"] += 1
            assert z >= 0
            stats["positive releases"] += 1


def grid(stats):
    # Exact bracketing on rational rectangles, with a strict lower x bound.
    for N in (257, 997, 1021):
        for A in (F(3, 2), F(13, 4), F(53, 2)):
            for low, high in ((F(1, 3), F(2, 3)), (F(0), F(1, 5))):
                count = 0
                for j in range((N+3)//4, N+1):
                    x = F(j, N)
                    z = A/x
                    u = z-int(z)
                    y = x*(1-u)
                    assert y == (1+int(z))*x-A
                    count += low <= u < high
                length = F(0)
                for k in range(int(4*A)+1):
                    left = max(F(1, 4), A/(k+high))
                    right = min(F(1), A/(k+low)) if k+low else F(1)
                    length += max(F(0), right-left)
                assert abs(count-N*length) <= 2*(int(4*A)+2)
                stats["release rectangles"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, totals = Random(149), Counter()
    for base in (4, 6, 10, 21, 103, 700):
        release(base, rng, totals)
    grid(totals)
    print(dict(totals))
