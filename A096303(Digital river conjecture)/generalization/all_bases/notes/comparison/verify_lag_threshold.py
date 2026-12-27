"""Exact local checks for LagThreshold. No estimates of limiting constants."""
from collections import Counter
from random import Random

from verify_weighted_boost import digits, signed


def val(x, b):
    assert x > 0
    k = 0
    while x % b == 0:
        x //= b
        k += 1
    return k


def persist(b, rng, stats):
    D = b-1
    for _ in range(130):
        n, m = rng.randrange(8, 16), rng.randrange(5, 12)
        N = n+m
        E, Q = b**n, b**(n-1)
        A = rng.randrange(1, 2*b)

        def inc(y, t):
            return signed(y, N, b)+A-digits(t, b)

        for k, h in ((1, n-6), (1, n), (2, n)):
            y = rng.randrange(-k*b**h, 0)
            i = rng.randrange(b**(h-1))
            assert inc(y, i) == (digits(y+k*b**h, b)+A
                                 +D*(N-h)-k-digits(i, b))
            stats["negative entrance"] += 1
        R = b**(N-1)
        z = rng.randrange(-2*E, 0)
        i = rng.randrange(Q)
        c = A-b
        new = signed(z, N+1, b)+c+2-digits(R+i, b)
        assert new == digits(z+2*E, b)+A+D*m-2-digits(i, b)
        r = -1-z
        assert -new == (digits(r, b)+1-(c+1)-D*(m+2)
                        -digits(Q-1-i, b))
        stats["later release"] += 1
        q = rng.randrange(1, b**(m-1))
        for j in (1, b*q, b*q+1, b**m-1, rng.randrange(1, b**m)):
            i = rng.randrange(Q)
            t = j*Q+i
            c = A-1+D*val(j, b)
            for w in (rng.randrange(-E, 0), rng.randrange(E)):
                y = (j-1)*E+w
                v = val(j-1, b) if j > 1 else m
                assert inc(y, t) == (signed(w, n, b)+c-digits(i, b)
                                     +D*v*(w < 0))
                assert (y-t+A-1-(w-i+A-2)) % D == 0
                stats["interval entry"] += 1
        for j in (0, 1, b*q, b*q+1, rng.randrange(b**m)):
            v = val(j, b) if j else m
            J = rng.randrange(b)
            i = rng.randrange(J*(Q//b), Q)
            t = j*Q+i
            w = rng.randrange(E)
            y = j*E+w
            new = i-J*(Q//b)
            assert inc(y, t) == digits(w, b)+A-J-digits(new, b)
            assert (y-t+A-1-(w-new+A-J-1)) % D == 0
            r = rng.randrange(E)
            assert -inc(j*E-1-r, t) == (digits(r, b)+1-A-D*(1+v)
                                        -digits(Q-1-i, b))
            stats["late reset"] += 1


def changes(b, rng, stats):
    D = b-1
    for K in set((1, b//3, b//2, D, rng.randrange(1, b))):
        digits2 = [b*t+z for t in range(K, 0, -1)
                   for z in range(K-t, -1, -1)]
        m = rng.randrange(5, 9)
        p0 = 7
        U0 = b**(p0+4)
        N = p0+4+m+6
        R = b**(N-1)
        shifts = [(k, b**p, p) for p in range(p0+3, p0-1, -1)
                  for k in digits2 if k*b**p <= U0]
        assert shifts[0][0]*shifts[0][1] == U0
        I = 0
        for (k, V, p), (kp, Vp, _) in zip(shifts, shifts[1:]):
            I += b**m * V
            l = val(I, b)-p
            U, Up = k*V, kp*Vp
            assert digits(U, b) <= K
            assert l >= m and U*K <= b*Up and Up < U
            assert b**m*Vp > Up+2 and (I+Up+2)*2 < R
            assert b*k+1 <= b**3
            Y = b*I-(b*k+1)*V
            i = rng.randrange(Up)
            w = rng.randrange((b*k+1)*V)
            assert digits(Y+w, b) >= (digits(I, b)+D*(l-2)-1
                                      +digits(w, b)-3*D)
            assert digits(I+i, b) == digits(I, b)+digits(i, b)
            r = rng.randrange(V)
            gain = digits(b*I-1-r, b)-digits(I+i, b)
            assert -gain == digits(r, b)+1-D*(l-1)-digits(b*b*V-1-i, b)
            stats["two-digit shifts"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(86)
    data = Counter()
    for base in (3, 4, 7, 12, 21, 40, 63, 99, 10**15+1):
        persist(base, gen, data)
        if base <= 100:
            changes(base, gen, data)
    print(dict(data))
