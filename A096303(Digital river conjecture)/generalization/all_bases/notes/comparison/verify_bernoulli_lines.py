"""Integer and rational checks for the measure changes in BernoulliLines."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_third_passage import digit_sum as s


def measure(z, b, r, L):
    """Mass from 0 to the nonnegative terminating fraction z."""
    t = F(z)
    n = 0
    while t.denominator != 1:
        assert b**16 % t.denominator == 0
        t *= b
        n += 1
        assert n <= 16
    mass = F(0)
    k = 0
    t = int(t)
    while t:
        t, d = divmod(t, b)
        if d:
            mass += L**k*r**s(t, b)*(1-r**d)/(1-r)
        k += 1
    return mass/L**n


def check(b, rng, tally):
    r = F(b+1, b+2)
    L = (1-r**b)/(1-r)

    def V(z):
        return measure(z, b, r, L)

    exact = F(0)
    for n in range(b**2):
        exact += r**s(n, b)
        assert exact == V(n+1)
        tally["unit cells"] += 1

    for _ in range(90):
        u, v = sorted(rng.sample(range(b**3+1), 2))
        u, v = F(u, b**3), F(v, b**3)
        a = rng.randrange(-2*b, 3*b)
        i, j = rng.randrange(b**3), rng.randrange(b**3)
        c = a+s(j, b)-s(i, b)
        t = rng.randint(-3, 3)
        B = F(b)**t
        M = max(1, B)
        scale = F(b)**rng.randint(-3, 3)
        x, y = u/M, v/M
        assert V(scale*b) == L*V(scale)
        one = V(scale*(i+y))-V(scale*(i+x))
        two = V(scale*(j+B*y))-V(scale*(j+B*x))
        assert two/one == r**(c-a)*L**t
        tally["local slope"] += 1

        k = rng.randrange(b*b)
        h = rng.randrange(b*b)
        cp = c+s(k, b)-s(h, b)
        assert r**(c-a)*r**(cp-c) == r**(cp-a)
        n = 7
        Q = b**n
        T, X = rng.randrange(Q), rng.randrange(Q)
        step = j*Q+X+s(j*Q+X, b)+a-s(i*Q+T, b)
        assert step-j*Q == X+s(X, b)+c-s(T, b)
        assert (j*Q+X-i*Q-T+a-1-(X-T+c-1)) % (b-1) == 0
        tally["removals"] += 1

        l = rng.randrange(1, 7)
        w = rng.randrange(b**l)
        assert s(w*b+1, b) == s(w, b)+1
        assert s(w, b) <= (b-1)*l
        assert V(F(w+1, b**l))-V(F(w, b**l)) == r**s(w, b)/L**l
        tally["subdivision"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(263), Counter()
    for base in range(2, 26):
        check(base, rng, counts)
    print(dict(counts))
