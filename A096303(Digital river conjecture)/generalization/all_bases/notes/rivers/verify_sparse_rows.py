"""Check the identities and finite counting steps used in SparseRows."""
from collections import Counter
from fractions import Fraction
from math import comb
from random import Random

from verify_successive_rows import s


def row_rules(b, rng, counts):
    D = b-1
    for _ in range(300):
        h = rng.randrange(8, 22)
        P = b**h
        a = rng.randint(-2*D, 3*D)
        d = P-D*h-a
        m = rng.randint(2, h//2)
        M = b**(h-m)
        j = rng.randint(1, b**m)
        Y = j*M
        w = rng.randrange(M)
        v = Y-1-w
        t = rng.randrange(1, b**(h+2))
        x = (t+1)*P-1-v
        z = v+s(v, b)+a-s(t, b)
        hold = int(z >= P)
        assert x+s(x, b)+d == (t+2-hold)*P-1-(z-hold*P)
        assert Y-1-z == w+s(w, b)+s(t, b)-D*(h-m)-s(j-1, b)-a
        counts["retreat"] += 1
        y = rng.randrange(P)
        x = (t+1)*P+y
        yp = y+s(y, b)+s(t+1, b)-D*h-a
        assert x+s(x, b)+d == (t+2)*P+yp
        counts["negative chart"] += 1
        U = sum(b**i for i in rng.sample(range(40), 5))
        start = 0
        while start < m and s(v//b**(h-start), b) < 2:
            start += 1
        V = b**(h-start)
        j0, x = divmod(v, V)
        i = rng.randrange(V)
        assert v+s(v, b)+a-s(U*P+i, b)-j0*V == x+s(x, b)+a+s(j0, b)-5-s(i, b)
        assert s((j0+1)*V//M, b) <= s(j0, b)+1
        counts["translated cell"] += 1


def combinatorial_checks(rng, counts):
    for k in (5, 20, 31, 84, 311):
        p = k//3
        c0 = k//5
        ratio = Fraction(comb(k+p+c0, p+c0), comb(8*k, p))
        assert ratio <= (2*k)**c0*Fraction(2, 7)**p
        counts["binomial"] += 1
    for _ in range(500):
        # A synthetic trajectory obeying the one-cell retreat bound.
        # A non-close sample must pass its charged grid level before the next.
        grid = sorted(set([0, 5000]+[rng.randint(10, 4990) for _ in range(50)]))
        R = 0
        charged, increased = set(), set()
        for _ in range(100):
            x = 10*R+rng.randrange(-9, 10)
            j = min(grid, key=lambda j: abs(x-10*j))
            assert R-1 <= x//10 <= R
            if abs(x-10*j) > 20:
                Y = min(y for y in grid if 10*y > x)
                assert Y not in charged
                charged.add(Y)
                R = max(R, Y)
            else:
                assert abs(j-R) <= 3
                new = min(5000, R+rng.randint(0, 7))
                if new > R:
                    assert R not in increased
                    increased.add(R)
                else:
                    for v in (10*R-9, 10*R+9):
                        assert abs(v-10*j) <= 60
                R = new
        assert len(increased) <= 7*len(grid) and len(charged) <= len(grid)
        counts["sample histories"] += 1


def smaller_rows(b, rng, counts):
    k, g = 100, 4
    h = 2*k
    P, M = b**h, b**(h-k)
    for _ in range(12):
        digits = rng.sample(range(1, k+1), 8)
        j = sum(b**(k-i) for i in digits)
        used = 0
        for l in range(k//4, 3*k//4+1):
            if any(l < i <= l+g for i in digits):
                used += 1
                continue
            R = b**(h-l)
            t = rng.randrange(P, 2*P)
            v = j//b**(k-l)
            x = (t+1)*P-1-j*M+rng.randint(-6*M, 6*M)
            assert abs(x-((t+1)*b**l-v)*R)*b**g <= 3*R
            counts["smaller rows"] += 1
        assert used <= g*s(j, b)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, result = Random(248), Counter()
    combinatorial_checks(rng, result)
    for base in range(2, 36):
        row_rules(base, rng, result)
        smaller_rows(base, rng, result)
    print(dict(result))
