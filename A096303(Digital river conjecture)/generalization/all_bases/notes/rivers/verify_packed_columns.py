"""Local checks for PackedColumns and LongPlacements.

The numerical parameters below are small demonstrations. The full length and
the uniform choice for infinitely many prefix sums use the analytic bounds.
"""
from collections import Counter
from math import gcd
from random import Random

from verify_single_drift import digits, length, order, primes
from verify_carry_cost import cost


def column(b, i, j):
    u = j//b**order(b, j)
    return (b-1)*int(u % i == 0 and gcd(u//i, b) == 1)


def make_pair(b, i, F, R, g, sign, rng):
    ps = primes(b)
    assert i % b
    exps = [order(prime, i) for prime, _ in ps]
    K = 2+max(e//a for e, (_, a) in zip(exps, ps))
    k = i
    for e, (prime, _) in zip(exps, ps):
        k //= prime**e
    B, S = b**R, b**(R-g)
    lo = S*(b**g//k-2)+rng.randrange(S)
    hi = S*(b**g//k+2)+rng.randrange(S)
    assert k*lo < B < k*hi
    pos = neg = 0
    size = 0
    for mask in range(2**len(ps)):
        L, step = 0, 1
        for idx, ((prime, a), e) in enumerate(zip(ps, exps)):
            f = K*a-e-((mask >> idx) & 1)
            mod = prime**(f+1)
            part = (prime**f-1-k*L)*pow(k*step, -1, mod) % mod
            L += part*step
            step *= mod
        L += b**(K+1)*rng.randrange(b**(R-K-1)-1)
        for idx, ((prime, a), e) in enumerate(zip(ps, exps)):
            assert order(prime, 1+k*L) == K*a-e-((mask >> idx) & 1)
        v, w = (hi, lo) if mask.bit_count() % 2 else (lo, hi)
        pos = pos*B**3 + F+B*v+B**2*L
        neg = neg*B**3 + F+B*w+B**2*L
        size += 3
    if sign < 0:
        pos, neg = neg, pos
    return pos, neg, B**size


def products(b, rng, stats):
    cut = 80
    g0 = length(b, 4*cut*(2*b+1))+1
    R = 3*g0+10
    B = b**R
    F = rng.randrange(B)
    assert all(j*F % B < B-cut for j in range(1, cut+1))
    targets = [(1, 1), (b+1, -1), (b-1, 1)]
    targets += [(p, -1) for p, _ in primes(b) if p < b]
    P = Q = 0
    for i, sign in targets:
        g = g0+rng.randrange(4)
        V, W, base = make_pair(b, i, F, R, g, sign, rng)
        P, Q = P*base+V, Q*base+W
    for j in range(1, cut+1):
        for c in (0, j-1, rng.randrange(j)):
            assert (j*F+c)//B == (j*F)//B
            stats["cleared carry"] += 1
        assert digits(b, j*P)-digits(b, j*Q) == sum(
            sign*column(b, i, j) for i, sign in targets)
        stats["packed products"] += 1


def overlap(b, rng, stats):
    p = 4
    J = b+3
    l, B = 3*p+8, b**(3*p+8)
    c = b**(p+2)
    a = ((B//J-1)//c+1)*c+1
    for r in (1, 5, 9):
        V = a*(B-1)*sum(B**(4*i) for i in range(r))
        assert V % (B**r-1) == 0
        for j in (1, J-1, J, 2*J, b**p, rng.randrange(1, b**p)):
            v = digits(b, j*V)-(b-1)*l*r
            assert v == r*cost(b, J, j)
            stats["separated fields"] += 1
        for _ in range(90):
            j = rng.randrange(B**5, B**(4*r+2))
            assert digits(b, j*V) >= (b-1)*l*r
            stats["overlap"] += 1


def rotation_and_sums(b, rng, stats):
    den = b**6
    for _ in range(25):
        x = rng.randrange(1, den)
        R = 71
        q = min(range(1, R+1), key=lambda t: min(t*x % den, (-t*x) % den))
        step = min(q*x % den, (-q*x) % den)
        assert R*step <= den
        if not step:
            continue
        Y = 4200
        data = Counter((b*(j*x % den))//den for j in range(1, Y+1))
        for i in range(b):
            assert abs(b*data[i]-Y)*den*step <= 4*b*(Y*step**2+q*den**2)
            stats["rotation frequencies"] += 1

    # Large individual errors cancel on neighboring inputs. The bounds
    # for endpoints must use the signed sums from the last switch.
    D = b-1
    p, J, A = 3, b+4, 2*b
    L = 40*p*A
    for trial in range(15):
        n = 2*(b**p//2)+J-1
        e = [0]*(n+1)
        for j in range(J, n, 2):
            value = rng.randrange(-j, j+1)*D
            e[j], e[j+1] = value, -value
        z = rng.randrange(n+1)
        signs = {}
        for j in range(n, J-1, -1):
            signs[j] = (z >= 0, z)
            t = e[j]-A*cost(b, J, j)
            if z < 0:
                z += D*(L+order(b, j))-1-digits(b, -1-z)+t
            else:
                z += digits(b, z)+t
        start = next((j for j in range(J, n+1)
                      if signs[j][0] != (z >= 0)), n)
        delta = sum(e[j]-A*cost(b, J, j) for j in range(J, start+1))
        for j in range(J, start+1):
            pos, x = signs[j]
            delta += (digits(b, x) if pos else
                      D*(L+order(b, j))-1-digits(b, -1-x))
        assert z == signs[start][1]+delta
        stats["signed sums"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(89)
    counts = Counter()
    for base in (4, 5, 6, 8, 10, 12, 15, 18, 30):
        products(base, gen, counts)
        overlap(base, gen, counts)
        rotation_and_sums(base, gen, counts)
    print(dict(counts))
