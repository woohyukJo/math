"""Finite identities in LongPowerRows, with integer checks at the small scales."""
from random import Random
from verify_first_excursion import digit_sum


def track(b, r, u, n, q, A):
    D = b-1
    s = lambda z: digit_sum(z, b)
    F = lambda z: z+s(z)
    P = b**r
    C = D*r+A
    d = P-C
    H = D*(r+2)
    i0 = b**n-b**(n+1-q)
    E = b**(u-q-2)
    assert s(i0) == D*(q-1)
    count = 0
    for t in range(min(200, b**(n+1-q))):
        assert s(i0+t-1) >= D*(q-1)+s(t)-1
        i = i0+t
        for v in (0, 1, E//2, E-1):
            y = v-E
            x = i*P+y
            v1 = F(v)+D*(r-u+q+2)+s(i-1)-C
            assert F(x)+d-(i+1)*P+E == v1
            count += 1
        for y in (0, 1, E, E+1):
            x = i*P+y
            y1 = F(y)+s(i)-C
            assert F(x)+d-(i+1)*P == y1
            if y >= E:
                assert y1-E <= F(y-E)+s(i)-C+1
            else:
                assert y1-E <= 3*H
            count += 1
    assert D*(r-u+q+2)+D*(q-1)-1-D*(q+2)-D*q-1 == D*(r-u-1)-2
    return count


def meetings(b, rng):
    D = b-1
    s = lambda z: digit_sum(z, b)
    m = D
    while m % 2 == 0:
        m //= 2
    for _ in range(100):
        h = rng.randrange(1, 3)
        M = b**h
        r = (M-1)//D+h
        P = b**r
        n = r+5
        N1 = b**n
        d = P-D*r+rng.randrange(2, 100)
        N2 = P-M
        S = P*N1
        y = rng.randrange(P)
        assert s(S+y)+d == 1+s(y)+d
        assert (S+y+d) % m == (y+d+1) % m
        i = rng.randrange(N1)
        x = i*P+rng.randrange(P)
        assert pow(2, N1+N2-i, m)*(x+d) % m == (
            pow(2, N2, m)*pow(2, N1-i, m)*(x+d)) % m


if __name__ == "__main__":
    rng = Random(217)
    total = 0
    for b in range(2, 15):
        meetings(b, rng)
        for q in (2, 3, 5):
            for A in (-3*b, -1, 0, b):
                total += track(b, 29, 18, 45, q, A)
    print(total, "row steps and 1300 clock joins checked")
