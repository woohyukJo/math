"""The shift identity, window charges and scalar estimates of RewardShift."""
from fractions import Fraction as Q
from math import isqrt
from random import Random

from verify_crossing_potential import log_bounds
from verify_frequency_grid import PI

W, K, UPPER = Q("1.74"), 104, 2**26
# Minimum P and maximum losses in millionths at 2^24 and at 2^25.
ROWS = ((1, 25000, 19500), (3, 25000, 19500), (4, 17500, 16300),
        (5, 12500, 11400), (6, 9900, 8800), (8, 7200, 6100),
        (10, 5900, 4900), (12, 5200, 4200), (16, 4400, 3500),
        (24, 3800, 2800), (32, 3500, 2600), (48, 3200, 2300))


def psi(t):
    assert 0 <= t < 1
    return log_bounds(1/(1-t))[1]-t


def average(t):
    return sum(t**i/(i*(i+1)) for i in range(2, 16))+t**16/(16*17*(1-t))


def constant(p):
    size = -(-isqrt(UPPER)//(4*p))
    H = sum(Q(1, i) for i in range(1, size+1))
    rate = 2*((H+Q(1, 2))/Q("1.41421")+Q(1, 2))/PI+Q(22, 42)
    return Q(".667")+W*rate


def loss(base, mass, rate):
    # E <= (mass*b+36)/b, M <= mass*b+2.
    assert mass < Q(".01")
    assert log_bounds(Q(UPPER))[1] < 19
    assert 2+3+19+4*(mass+Q(25, base)) < 36
    e = mass+Q(36, base)
    a = mass*Q(base, base-1)+rate
    assert a < Q(1, 26)-Q(1, 2**26-1)
    return a+e/(1-e)


def bounds():
    assert Q("1.41421")**2 < 2
    assert Q(2, 3)+Q(1, 3*4096) < Q(".667")
    assert log_bounds(Q(2))[1]+Q(1, 4) < 1
    assert log_bounds(Q(3, 2))[0] > 0
    a = 1/(K*PI)
    for j, base in enumerate((2**24, 2**25), 1):
        # Triangular window.
        h = 13 if j == 1 else 15
        t = Q(base, h*(base-1))
        assert Q(base, base-h) < Q("1.001")
        err = a+W*h*Q("1.001")/isqrt(base)
        tri = loss(base, 3*constant(1)/isqrt(base), err+psi(t))
        for row in ROWS:
            p = row[0]
            pick = tri
            if p >= 3:
                x = a/p+constant(p)/isqrt(base)
                pick = min(pick, loss(base, x, average(Q(base, p*(base-1)))))
            print("base, P lower, cost in millionths", base, p, -(-pick*10**6//1))
            assert pick < Q(row[j], 10**6)


def shift():
    # Write e^a as a formal variable. The cumulative cancellation is exact.
    rng = Random(433)
    for b in (128, 303, 4097):
        D = b-1
        d, w = D & -D, 0
        z, s = Q(d, D), Q(0)
        for _ in range(90):
            j = 1+d+D*rng.randrange(-3, 5)
            v = Q(rng.randrange(1, 500), 200)
            g = Q(j, b)-v
            z1 = z+(Q(j, b)-1)/D
            d, w = 2*d % D, (w+j) % b
            assert (z1-(Q(d, D)-Q(w, b))).denominator == 1
            assert D*(z1-(s+g)/D-(z-s/D)) == v-1
            z, s = z1, s+g


def windows():
    for L in range(1, 21):
        for n in range(1, 3*L+2):
            inp, plus, minus = [[0]*n for _ in range(3)]
            ends = 0
            for i in range(1-L, n+L-1):
                lo, hi = max(0, i-L+1), min(n-1, i+L-1)
                w = [L-abs(j-i) for j in range(lo, hi+1)]
                if i-L+1 < 0 or i+L > n:
                    ends += max(w)
                for j, weight in enumerate(w, lo):
                    inp[j] += weight
                    for q in range(j, hi):
                        plus[q] += weight
                    for q in range(lo, j):
                        minus[q] += weight
            assert min(inp) == max(inp) == L*L
            assert ends <= 3*L*L
            assert max(plus+minus) <= (L-1)*L*L
            for j in range(n):
                costs = list(range(1, j+1))+list(range(1, n-j))
                assert all(x <= index for index, x in enumerate(sorted(costs), 1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    shift()
    windows()
    bounds()
