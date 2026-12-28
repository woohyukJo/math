"""ShortBand certificate. All acceptance tests use integer arithmetic."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from math import exp, expm1, log

from verify_bernoulli_lines import measure


def digit_sum(n, b):
    total = 0
    while n:
        n, d = divmod(n, b)
        total += d
    return total


def root(b, p, round_down):
    # Floating point is only a suggestion. The final check uses integers.
    lo, hi = 0.0, 1.0
    for _ in range(45):
        z = (lo+hi)/2
        if log(expm1(-b*z)/expm1(-z)) > p*z:
            lo = z
        else:
            hi = z
    M = 10**6
    return (int(M*exp(-hi))+(0 if round_down else 1), M)


class Grid:
    def __init__(self, b, power, n, v, r, a, g):
        self.b = b
        self.order = v
        self.den = b**v
        D = b-1
        X, Y = r
        H = [X**j*Y**(D-j) for j in range(b)]
        S = sum(H)
        assert 0 < X < Y and a > g and 1 <= n <= v
        assert S*X**power[0] >= Y**(D+power[0])
        assert S*X**power[1] <= Y**(D+power[1])
        # Units of 1 / (Y*S**v) for the spatial measure,
        # after clearing a factor X**(a-g) in the charge calculation.
        self.weight = H
        self.pref = [0]
        for w in H:
            self.pref.append(self.pref[-1]+w)
        self.tab = [[z*S**i for z in self.pref] for i in range(v)]
        self.whole = S**v
        # round the allowed increment up to the next unit of 1/(Y*S**v)
        self.charge = []
        for k in range(n*D+1):
            u = S**(v-n)*Y**(1+D*n+a-g-k)*X**k
            self.charge.append((u+X**(a-g)-1)//X**(a-g))
        self.q, self.t = X, Y
        self.W = [b**j for j in range(v)]

    def go(self, x, cost):
        V, b = self.order, self.b
        q, w = divmod(x, self.den)
        assert 0 <= q <= 1
        digits = []
        for _ in range(V):
            w, d = divmod(w, b)
            digits.append(d)
        y = 0
        for i, d in enumerate(digits):
            y = self.tab[i][d]+self.weight[d]*y
        Z = self.whole*self.t
        y = y*(self.q if q else self.t)+q*Z+self.charge[cost]
        q = int(y >= Z)
        if q and y >= Z+self.whole*self.q:
            return 2*self.den
        y -= q*Z
        factor = self.q if q else self.t
        y = (y+factor-1)//factor
        if y == self.whole:
            return (q+1)*self.den
        for i in range(V-1, -1, -1):
            d = bisect_right(self.tab[i], y)-1
            if d == b:
                return (q+1)*b**(i+1)
            q = q*b+d
            y = (y-self.tab[i][d]+self.weight[d]-1)//self.weight[d]
        return q+int(y>0)


def two_digits(b, a):
    D, M = b-1, b*b
    for d0 in range(D & -D, D, D & -D):
        d, m = d0, -3
        for i in range(4, M):
            if b*(i+1-M)-a+d+D*m >= 0:
                break
            k = (b-a+d-m)//b
            q = i+m+k
            assert 0 <= q < M
            m += 2*d//D-k-q//b+i//b
            d = 2*d % D
        else:
            return False
    return True


def prefix_max(b, x):
    assert x >= 0
    y, d = x, 1
    best = x+digit_sum(x, b)
    while y:
        y, q = divmod(y, b)
        if q:
            z = (x//d)*d-1
            best = max(best, z+digit_sum(z, b))
        d *= b
    return best


def ceiling(b, x):
    a = b//2+2
    for _ in range(1200):
        z = prefix_max(b, x)-(b-1)-a
        if z <= x:
            return x
        x = z
    raise AssertionError((b, x))


def carry(b, counts):
    D = b-1
    a = b//2+2
    for k in range(2, 64):
        K = D*k
        if K-D-a-2 < 0:
            continue
        v = ceiling(b, K-D-a-2)
        assert v+1 < b**k
        z = K+a-2-prefix_max(b, v)
        if z < 0:
            assert -z < b**k
            z2 = K+a-3-prefix_max(b, -1-z)
            assert z2 >= 2*b, (b, k, K, v, z, z2)
        counts["low carries"] += 1
    k = 64
    while k < 160*b:
        j = k+k//8
        v = ceiling(b, D*j)
        assert 100*v <= 165*D*k, (b, k, j, v)
        k = j+1
        counts["groups of carries"] += 1


def cap(b, a, n, v=6):
    g = 3 if b <= 16 else 2
    K = g+(3*b+7)//8-1, b*b-2*(b-1)-g
    r1, r2 = root(b, K[0], False), root(b, K[1], True)
    W = [Grid(b, K, n, v, r, a, g) for r in (r1, r2)]
    Q = b**v
    costs = [digit_sum(j, b) for j in range(b**n)]
    for i in (2, 1):
        initial = i*Q//10
        y = initial
        for cost in costs:
            z = min(m.go(y, cost) for m in W)
            assert z >= y
            y = z
            if y >= Q+initial:
                break
        if y < Q+initial:
            return F(Q+initial-y, Q)
    return None


def test(b, counts):
    D = b-1
    if D & (D-1) == 0:
        counts["no nonzero cycle"] += 1
        return F(1)
    carry(b, counts)
    if b >= 69:
        assert 4*(2*D.bit_length()+2) <= b-5
        a = 3*D//4+4
    else:
        a = next(i for i in range(b//2+3, D+1) if two_digits(b, i))
    assert b//2+3 <= a <= D
    assert a+1-2*D <= -(D+1)//2-3
    for n in (1, 2):
        margin = cap(b, a, n)
        if margin:
            counts["depth "+str(n)] += 1
            return margin
    raise AssertionError(("no upper cap", b, a))


def verify_grid():
    # Cross-check rounded inverses against direct rational digit masses.
    for b in (11, 23):
        r = F(17, 20)
        L = (1-r**b)/(1-r)
        Q = b**4
        grid = Grid(b, (1, 100), 2, 4, (17, 20), 7, 2)
        for start in range(0, 2*Q, Q//30):
            for count in (0, 1, b, 2*(b-1)):
                end = grid.go(start, count)
                target = measure(F(start, Q), b, r, L)+r**(count-5)/L**2
                assert start <= end <= 2*Q
                if end < 2*Q:
                    assert measure(F(end, Q), b, r, L) >= target
    for b in range(11, 40):
        best = 0
        for x in range(4*b*b):
            best = max(best, x+digit_sum(x, b))
            assert prefix_max(b, x) == best


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify_grid()
    counts = Counter()
    margin = min(test(b, counts) for b in range(11, 128))
    assert margin > F(1, 1000)
    print(dict(counts), "minimum margin in millionths", int(10**6*margin))
