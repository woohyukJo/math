"""Checks for WeightedBoost. The weights use a rational exponential base.

No extrapolation in the number of digits or in the radix is used.
"""
from collections import Counter
from fractions import Fraction as Fr
from math import exp, floor, isclose, log
from random import Random


def digits(x, b):
    assert x >= 0
    n = 0
    while x:
        x, t = divmod(x, b)
        n += t
    return n


def signed(x, h, b):
    j, z = divmod(x, b**h)
    return j+digits(z, b)


def signed_rules(b, rng, c):
    for _ in range(400):
        h = rng.randint(6, 15)
        k = rng.randrange(1, h-2)
        N = b**k
        j = rng.randrange(N)
        B = b**(h-k)
        q = rng.randrange(-2*N, 5*N)
        low = q % b
        t = rng.randrange(B//b)
        u = rng.randrange(-low*B, (b-low)*B)
        x = q*B+u
        p = signed(q, k, b)
        delta = p-digits(j, b)
        assert (delta-q+j) % (b-1) == 0
        assert signed(x, h, b) == p+signed(u, h-k, b)
        assert signed(x, h, b)-digits(j*(B//b)+t, b) == (
            delta+signed(u, h-k, b)-digits(t, b))
        c["translated cells"] += 1
        i = rng.randrange(b*N)
        r = rng.randrange(B)
        v = i*B-1-r
        assert signed(v, h, b) >= (b-1)*(h-k)-1-digits(r, b)
        assert digits(t, b)+digits(b**(h-1)-1-t, b) == (b-1)*(h-1)
        c["fall bounds"] += 1


def weights(b, rng, c):
    # At lambda = -log(r), the weights and their lambda derivatives are exact.
    r = Fr(40*b**2-1, 40*b**2)
    mu = sum(r**i for i in range(b))/b
    mean = sum(i*r**i for i in range(b))/(b*mu)
    for _ in range(100):
        k = rng.randint(1, 4)
        K = rng.randint(1, 3)
        q = rng.randrange(-b**k, 2*b**k)
        low = q % b
        z = rng.randrange(-low*b**K, (b-low)*b**K)
        val = signed(q*b**K+z, K+k, b)
        p = signed(q, k, b)
        small = signed(z, K, b)
        rho = r**val/mu**(K+k)
        a = r**p/mu**k
        g = r**small/mu**K
        assert rho == a*g
        assert rho*((K+k)*mean-val) == a*g*(k*mean-p)+a*g*(K*mean-small)
        c["density and derivative"] += 1
        assert sum(r**signed(q*b+i, k+1, b) for i in range(b)) == (
            b*mu*r**signed(q, k, b))
        c["grid primitive"] += 1


def changes(b, rng, c):
    tau = log(b)/10000
    A = floor(b*b/log(b))+0.5
    for _ in range(100):
        a = rng.randrange(int(A), 18*b**2)
        p = rng.randint(0, 20*b)
        j = rng.randint(0, 20*b)
        d = p-j
        z = (a-A)/(b*b)
        u = z+d/(b*b)
        l = tau*(1+z/100)/(b*b)
        kappa = tau/(100*b**4)
        lhs = exp(-l*d+tau*(u+u*u/200))
        rhs = exp(tau*(z+z*z/200)+kappa*d*d/2)
        assert isclose(lhs, rhs, rel_tol=5e-15)
        c["quadratic compensation"] += 1


def grids(b, rng, c):
    D = b-1
    N = b**3
    for offset in (0, N//3, N//2, 2*N//3, N-1):
        y = offset*100
        lo = y//100
        q = []
        bad = set()
        for j in range(N):
            start = y
            y += 100+rng.randrange(b)
            q.append(start//100)
            if y//(100*b) != start//(100*b):
                bad.add(j)
            assert (signed(q[-1], 3, b)-digits(j, b)) % D == (start//100-j) % D
            c["residue"] += 1
        variation = sum(abs(signed(v, 3, b)-signed(u, 3, b)) for u, v in zip(q, q[1:]))
        assert variation <= 2*(q[-1]-lo)+signed(lo, 3, b)
        assert len(bad) <= 1+(y//100-lo)//b
        c["variation"] += 1
        middle = [j for j in range(N) if D <= 4*((q[j]-j) % D) <= 3*D]
        for j in middle:
            assert abs(signed(q[j], 3, b)-digits(j, b))*4 >= D
            c["middle"] += 1
    # A translated interval has the same sum over full lower digit periods.
    for offset in (N//3, N//2, 2*N//3):
        n = N//4
        diff = sum(digits(offset+j, b)-digits(j, b) for j in range(n))
        assert diff >= n*(b/3-10)
        c["initial fourth"] += 1


def shift_tests(b, rng, c):
    D = b-1
    kmax = b//16
    k, p = 1, 12
    m = 4
    I = 0
    while p >= 5:
        V = b**p
        U = k*V
        if k == 1:
            kp, pp = kmax, p-1
        else:
            kp, pp = k//2, p
        Up = kp*b**pp
        I += b**m*V
        assert I <= 2*b**(m+12)
        assert 32*Up >= U >= 2*Up
        assert (k+1)*V <= 256*Up
        assert b**(m+pp) > Up+2
        l = 0
        temp = I
        while temp % b == 0:
            l += 1
            temp //= b
        assert l >= p+m
        Y = b*(I-(k+1)*V)
        for w in [0, rng.randrange((k+1)*b*V), (k+1)*b*V-1]:
            assert digits(Y+w, b) == digits(I, b)+D*(l-p)-(k+1)+digits(w, b)
            c["boost prefix"] += 1
        for i in [0, Up-1, rng.randrange(Up)]:
            assert digits(I+i, b) == digits(I, b)+digits(i, b)
            r = rng.randrange(V)
            A = 4*b//5
            y = b*I-1-r
            new = y+digits(y, b)+A-digits(I+i, b)
            reverse = r+digits(r, b)+kp-A-D*(l+1-pp)-digits(Up-1-i, b)
            assert b*I-1-new == reverse
            assert kp-A-D*(l+1-pp) <= -A
            c["boost wait"] += 1
        k, p = kp, pp


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(80)
    stats = Counter()
    for base in range(4, 26):
        signed_rules(base, rng, stats)
        grids(base, rng, stats)
        if base < 15:
            weights(base, rng, stats)
    for base in (10**4, 10**6+3, 10**9+1):
        changes(base, rng, stats)
    for base in (35, 45, 67, 120, 691, 5551, 2**25+1):
        shift_tests(base, rng, stats)
    print(dict(stats))
