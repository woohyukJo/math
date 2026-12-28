"""Fixed-base checks for ShortRelease and DenseEntry."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, log
from random import Random

from verify_single_drift import digits
from verify_zero_lead_rows import cycles, orbit_count
from verify_half_rows import U, bounds


def exp_bounds(x):
    assert 0 <= x <= 7
    a = z = F(1)
    for j in range(1, 40):
        a *= x/j
        z += a
    return z, z+a/4


def constants():
    j, l, e = F(55, 1000), F(88, 100), F(1, 128)
    x = F(41, 1000)*(F(78, 100)+(1+j+e-l)/2)
    assert (l+e)*exp_bounds(x)[1] < 1-j-e
    for c, g, a in ((655, 38, 10), (470, 68, 26)):
        c = F(c, 100)
        assert 128*(1-1/exp_bounds(c)[0])/c > exp_bounds(c*g/100)[1]
        assert (1-1/exp_bounds(c*(1-l))[1])/exp_bounds(c*a/100)[0] < 1-1/exp_bounds(c*j)[0]
    assert F(959, 1000)**2*(1+F(959, 1000)) > 1
    assert 2+F(2, 3) < sum(F(2, 3)**k for k in range(128))
    assert 2*exp_bounds(F(47, 10)*F(126, 128))[0]**(-1) < 1-1/exp_bounds(F(47, 10))[0]
    for lo, hi, r, N, k in ((22, 42, F(98, 100), 24, 270),
                            (34, 56, F(9866, 10000), 48, 130),
                            (48, 60, F(99, 100), 65, 95)):
        assert r**(1024*lo//100) < 1-r
        assert r**(-N-2)+r**1024 < 1+r*r
        assert (70-hi)*F(1024, 100) >= F(k*1024, 1000)+3+F(2, 1024)
        s = F(k, 1000)-F(1, 1024)
        assert 3/s < (N+1)/2 and 9 < 1024*s*s


def coordinates(b, rng, stats):
    D = b-1
    digit = lambda x: digits(b, x)
    A = rng.randint(-(D//5), (b+2)//3)
    h = rng.randrange(6, 17)
    P = b**h
    Q, R, u = P//b, P//(b*b), P//(b**3)
    j = rng.randrange(2, b-3)
    t = rng.randrange(R-u)
    assert A+j+1-digit(j*Q+u+t) == A-digit(t)
    t = rng.randrange(Q-R)
    assert A+j+1-digit(j*Q+R+t) == A-digit(t)
    for _ in range(6):
        z = rng.randrange(-R, R)
        adj = digit(z) if z >= 0 else D*(h-2)-1-digit(-1-z)
        assert digit(Q-R+z) == D+adj
        assert (Q-R+z+A-1-(z+A+D-1)) % D == 0
        t = rng.randrange(u)
        val = Q-R+z
        assert val+digit(val)+A-digit(t) == Q-R+z+adj+A+D-digit(t)
        stats["signed positions"] += 1
    l = rng.randrange(2, b-2)
    w = rng.randrange((b-l)*R)
    y = rng.randrange((b-l+1)*Q)
    assert digit((l-1)*Q+y)+A+1-digit(l*R+w) == A+digit(y)-digit(w)
    stats["same-record tails"] += 1


@lru_cache(None)
def proposal(p):
    a, c = 0.5, 1.
    for _ in range(54):
        z = (a+c)/2
        if z**p < 1-z:
            a = z
        else:
            c = z
    r = int((a-1.e-11)*U)
    assert 0 < r < U and bounds(r, p)[1] < U-r
    return r


def positions(b, p):
    r = proposal(p)
    z = 1+(r/U)**2-(r/U)**b
    N = int(log(z)/(-log(r/U)))-2
    term = U+bounds(r, 2)[0]-bounds(r, b)[1]
    assert N >= 1 and N+6 <= b and term*bounds(r, N+2)[0] > U*U
    return N


def table_bound(b, c):
    D = b-1
    G = orbit_count(b, len(c))
    u = len(c)//G
    coarse = min(3*u, D//2)*G

    def mult(arr):
        best = 1
        for g in range(6, b//2+3):
            score = 3
            for d in arr:
                v = (g-1-d) % D
                score = min(score, 1+(2*v <= D+g-1)+(0 < 2*v <= g-1))
                if score <= best:
                    break
            best = max(best, score)
            if best == 3:
                break
        return best

    return coarse, lambda: u*sum(mult(c[i::G]) for i in range(G))


def rotation(b, period):
    start = q = pow(b, period, period)
    orders = []
    while True:
        d = period//gcd(period, 1+(b-1)*q)
        orders.append(d)
        q = q*b % period
        if q == start:
            break
    assert all(x*y >= period for x, y in zip(orders, orders[1:]+orders[:1]))
    return Counter(orders)


def check(b, stats):
    choices = list(cycles(b))
    if not choices:
        return
    tests = {}
    rho = 285 if b < 640 else 300
    for p in range((22*b+99)//100, 60*b//100+1):
        q = min(60*b//100, p+8*b//100)
        N = positions(b, p)
        K = ((1000-rho)*b*b-1000*(q+3)*b-2000)//(1000*b)
        assert 1 <= K <= (23*b+39)//40-5
        assert (K+q+3)*1000*b+2000 <= (1000-rho)*b*b
        tests[N] = min(tests.get(N, K), K)
        stats["coefficient bands"] += 1
    for c in choices:
        rot = rotation(b, len(c))
        worst = min(K*sum(min(N, d)*v for d, v in rot.items()) for N, K in tests.items())
        coarse, fine = table_bound(b, c)
        if worst <= coarse*sum(rot.values()):
            coarse = min(coarse, fine())
            stats["refined"] += 1
        assert worst > coarse*sum(rot.values()), (b, c[0], len(c), worst, coarse)
        stats["cycle tests"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    constants()
    stats, rng = Counter(), Random(369)
    for b in range(128, 1024):
        for _ in range(5):
            coordinates(b, rng, stats)
        check(b, stats)
    print(dict(stats))
