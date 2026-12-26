"""Integer and rational identities for SpeedBCeiling, SpeedBRecords, FiniteClasses.

The computations use small cut indices and symbolic heights for the long
repunit construction. They do not test the asymptotic base cutoff.
"""

from collections import Counter
from fractions import Fraction
from random import Random

from verify_critical_passages import odd_part, s


def F(x, b):
    return x+s(x, b)


def exponents(counts):
    R, lam = Fraction(1, 10), Fraction(1, 12)
    beta = R+lam
    loss = beta+lam+R
    grid = Fraction(1, 2)-R
    assert loss == Fraction(11, 30) < grid == Fraction(2, 5)
    assert lam < R and R+Fraction(1, 2) < 1
    for i in range(101):
        x = Fraction(i, 50)
        for j in range(-50, 51):
            z = Fraction(j, 50)
            f = lambda v: 8*v-v*v
            assert f(x+z)-f(x) == (8-2*x)*z-z*z
            counts["quadratic exponent"] += 1


def grid_checks(b, rng, counts):
    D = b-1
    S = b**8
    M, Q = S//b**3, S//b
    for _ in range(350):
        a = b+rng.randint(-b//5, b//5)
        q, j = rng.randrange(b*b-1), rng.randrange(b*b)
        assert s(q+1, b) <= q % b+q//b+1
        assert s(j, b) >= j % b
        x, i = rng.randrange(4*S), rng.randrange((b-j % b)*Q)
        xt, it = (q+1)*S+x, j*Q+i
        local = a+s(q+1, b)-s(j, b)
        assert F(xt, b)+a-s(it, b)-(q+1)*S <= F(x, b)+local-s(i, b)
        assert (xt-it+a-1-x+i-local+1) % D == 0
        counts["prefix inequalities"] += 1

        j = rng.randint(1, b)
        I, Y = j*Q, j*S
        i = rng.randrange(M)
        t = I-M+i
        assert s(t, b) == j-1+2*D+s(i, b)
        assert a+s(Y, b)-s((I-M)//M, b) <= a+1-2*D
        r = rng.randrange(S)
        out = F(Y-1-r, b)+a-s(t, b)
        assert Y-1-out == F(r, b)-D-a-s(I-1-t, b)
        if j < b:
            for i in (0, 1, 2, rng.randrange(Q)):
                out = F(Y-1-r, b)+a-s(I+i, b)
                assert Y-1-out == F(r, b)+1-8*D-a+s(i, b)
                counts["recovery"] += 1
        counts["coarse end cells"] += 1

        B = b*S
        U = b**rng.randrange(3, 6)
        t = rng.randrange(U, S)
        assert s(t, b) <= 1+s(t-U, b)
        z = rng.randrange(-2*B+1, 0)
        c = a-b
        assert (z+B-t+a-1-(z-t+c+1)) % D == 0
        counts["shift and phase"] += 1


def after_two(b, A, tau, w, H):
    D = b-1
    v = H-2-A-F(w, b)-s(tau-1, b)
    for i in reversed(range(tau-1)):
        assert v > 0
        v = F(v, b)-A-D-s(i, b)
    z1 = H+D+A-2-F(v, b)
    assert z1 < 0
    return H+D+A-3-F(-1-z1, b)


def collisions(b, counts):
    D = b-1
    odd = odd_part(D)
    if odd == 1:
        return
    phase = D//odd
    A = b+1
    for d in (D, 2*D, 5*D):
        q, r = divmod(d+1+s(d-1, b), D)
        assert r == 0 and b**q > d
        X = 7*b**(q+1)+b**q-d
        assert F(X, b) == F(X+d, b)
        counts["equal lead"] += 1
    for ta, tb in ((2, 1), (4, 1), (6, 3)):
        def overshoot(tau):
            p = phase*pow(2, -tau, odd) % D
            return (p+1-A-tau) % D
        wa, wb = overshoot(ta), overshoot(tb)
        assert pow(2, ta, D)*(wa+A-1+ta) % D == phase
        assert pow(2, tb, D)*(wb+A-1+tb) % D == phase
        N = 64*D
        J = (b**N-1)//D
        U = (ta+tb)*N//2
        def pair(lam):
            base = J*b**lam
            H = base+U
            assert H % D == 0
            return (base-after_two(b, A, ta, wa, H),
                    after_two(b, A, tb, wb, H)-base)
        f, j = pair(20)
        assert min(f, j) > 0 and (f+j) % D == 0
        lam, r = divmod(2+F(f-1, b)+F(j, b), D)
        assert r == 0 and pair(lam) == (f, j)
        base = J*b**lam
        assert F(base-f, b) == F(base+j, b)
        counts["unequal lead"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rand = Random(58)
    total = Counter()
    exponents(total)
    for base in range(4, 55):
        grid_checks(base, rand, total)
        if base < 20:
            collisions(base, total)
    print(dict(total))
