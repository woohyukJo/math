"""Exact coordinate tests for SplitRows. No assumption on a computed front."""
from collections import Counter
from fractions import Fraction
from math import ceil
from random import Random


def digits(x, b):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def prefixes(b, rng, stats):
    D = b-1
    h = rng.randrange(4, 15)
    P, Q, H = b**h, b**(h-1), D*h
    U = rng.randrange(1, b**6)*b+rng.randrange(1, b)
    Y = U*P**2
    Z = Y-P*Q
    A = rng.randint(1, 3*b//2)
    a = A+1-D
    e = P-H-A-digits(U, b)
    assert e >= 0
    assert Z == (U*b-1)*P*Q
    assert digits(Z, b)+e == P-H-a
    assert digits(Y, b)+e == P-H-A
    for v in [rng.randrange(P), -rng.randint(1, H), P-1, 0]:
        i = rng.randrange(Q-1)
        X = Z+(i+1)*P-1-v
        new = X+digits(X, b)+e
        raw = (v+digits(v, b)+a-digits(i, b) if v >= 0 else
               v+H+a-digits(i+1, b)-digits(-1-v, b))
        assert new == Z+(i+2)*P-1-raw
        assert (v-i+a-1+X+e) % D == 0
        j, w = i+1, raw
        if raw >= P:
            j, w = i, raw-P
            stats["held clock"] += 1
        assert (w-j+a-1+new+e) % D == 0
        stats["signed step"] += 1
        if v >= 0:
            p = rng.randrange(v//Q+1)
            u = v-p*Q
            t = P-1-u
            assert raw-p*Q == u+digits(u, b)+a+p-digits(i, b)
            assert P-1-(raw-p*Q) == t+digits(t, b)-a-p-digits(P-1-i, b)
            stats["paired coefficients"] += 1


def arrivals(b, rng, stats):
    D = b-1
    m = D // (D & -D)
    h = 7
    P, Q, H = b**h, b**(h-1), D*h
    den = 100
    xi = Fraction(rng.randrange(501), 1000)
    A = ceil(b*(xi+Fraction(rng.randint(4, 95), den)))
    a = A+1-D
    c = Fraction(A, b)-xi
    eps = Fraction(1, den)
    assert 4*eps <= c <= 1-4*eps
    U = 2*b+1
    Y = U*P*P
    Z = Y-P*Q
    e = P-H-A-digits(U, b)
    p = ceil(b*(xi+eps/3))-a
    assert 1 <= p < b
    assert (1-c+eps)*P-1-p*Q >= eps*P/2
    assert Fraction(a+p, b) > xi+eps/5
    p = ceil(b*(1-c-eps/2))
    assert Fraction(a+p, b) <= xi-eps/3
    assert p*Q+eps*P/8 <= (1-c-eps/4)*P
    stats["margins"] += 1
    for sigma in [0, 1]:
        cap = (1-c-eps/4 if sigma else eps/4)*P
        for v in [-1, -H, 0, rng.randrange(int(cap)), int(cap)]:
            X = Y-1-v
            if v < 0:
                i1, arrival = 0, X
            else:
                i1, arrival = 1, X+digits(X, b)+e
                assert Z <= X < Y
            u = arrival-Y
            assert 0 <= u <= P+2*H
            if i1:
                assert u >= (c+eps/5 if sigma else 1-eps/3)*P
            else:
                assert u <= H
            d = P-H-A
            assert (u+d-arrival-e) % D == 0
            j = rng.randrange(Q//10)
            used = Q-1-j+1-sigma+i1
            N = 3*(Q+1)
            assert used+N-i1 == Q+N-j-sigma
            phase = (arrival+e)*pow(2, -used, m) % m
            assert (u+d)*pow(2, -i1, m) % m == phase*pow(2, Q-j-sigma, m) % m
            stats["first arrival"] += 1


def paths(b, h, stats):
    """Exhaust short local paths, including their actual first crossing."""
    D = b-1
    H, P, Q = D*h, b**h, b**(h-1)
    for A in [b//5, b//2, b, 6*b//5]:
        U = 2
        Y = U*P*P
        Z = Y-P*Q
        e = P-H-A-U
        a = A+1-D
        for j in range(min(Q-1, 3)):
            for x in range(0, P, max(1, P//80)):
                X, i, v = Z+j*P+x, j, P-1-x
                steps = held = 0
                while X < Y:
                    assert X == Z+(i+1)*P-1-v
                    assert -P <= v < P and i < Q
                    X += digits(X, b)+e
                    steps += 1
                    if v >= 0:
                        v += digits(v, b)+a-digits(i, b)
                    else:
                        v += H+a-digits(i+1, b)-digits(-1-v, b)
                    if v >= P:
                        v -= P
                        held += 1
                    else:
                        i += 1
                assert X == Z+(i+1)*P-1-v
                assert i in (Q-1, Q)
                assert steps == Q-j-(1-held)+(i-Q+1)
                stats["paths"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(76)
    stats = Counter()
    for radix in [*range(7, 70), 10**5+3, 2**45, 10**60+1]:
        for _ in range(50):
            prefixes(radix, rng, stats)
            if radix >= 10**5:
                arrivals(radix, rng, stats)
    for radix in range(9, 30):
        paths(radix, 2, stats)
    print(dict(stats))
