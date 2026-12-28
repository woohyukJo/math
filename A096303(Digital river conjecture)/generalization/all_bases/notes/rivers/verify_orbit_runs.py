"""Arithmetic for the two step sizes in OrbitRuns."""
from collections import Counter
from random import Random

from verify_half_rows import base_test
from verify_zero_lead_rows import cycles, orbit_count
from verify_single_drift import digits


def parameters(b, rng, counts):
    D = b-1
    H = (b-1).bit_length()
    R = (b-2).bit_length()
    k = 0
    while 3**k < (b+4)//5:
        k += 1
    if b >= 4096:
        N = 8*H+11+k+4
        A = b//2+2+N
        assert A*100 <= 54*b
        g = (431*b-1140*R)//(1000*R)+1
        # Upper bound only, using .52 log b <= .37 H.
        E = (37*H+99)//100
        assert b-A+g-E-1 >= b//2+1
    elif b < 192:
        if D & (D-1) == 0:
            return
        A, N, g = base_test(b, Counter())
        assert 0 <= b-A-(3*b+7)//8-1
        counts["endpoint bases"] += 1
    else:
        N = 21
        A = b//2+2+N
    C = (b+2)//3
    assert C < A
    J = b//2+1
    for c in [0, 1-(3*b+7)//8, rng.randrange(1-(3*b+7)//8, 1)]:
        B = b-A+c-2
        assert 0 <= B < J and B+1 <= D and C-c+1 < b
        assert A-D+B+1 == c
        assert B+1+J-B-1 == J
        counts["widths"] += 1


def blocks(b, rng, counts):
    D, C = b-1, (b+2)//3
    A = b//2+11
    c = rng.randint(1-(3*b+7)//8, 0)
    B = b-A+c-2
    J, W = b//2+1, b//2+1-B
    P = b**rng.randrange(6, 11)
    Q, H = P//b, D*digits_length(P, b)
    s = lambda x: digits(b, x)
    V = (b**13-1)//D
    for j in {0, B, rng.randrange(B+1)}:
        assert s(V*b-(B+1-j))-s(V) == A-c+j
        for k in {0, rng.randrange(W) if j == B else 0}:
            u = rng.randrange((b-k)*Q)
            t = j*P+k*Q+u
            z = rng.randrange(P-(j+k)*Q)
            w = (j+k)*Q+z
            assert s(w)+c-s(t) == s(z)+c-s(u)
            assert ((j+k)*Q-j*P-k*Q) % D == 0
            X = (t+1)*P-1-w
            Y = X+s(X)+P-H-c
            assert Y == (t+2)*P-1-(w+s(w)+c-s(t))
            R = (j+k+C-c)*Q
            if R < P:
                x = rng.randrange(P-R)
                assert s(R+x)+c-s(t) == s(x)+C-s(u)
                assert P-R <= (b-k)*Q
            counts["actual steps"] += 1
    for cycle in cycles(b):
        n = len(cycle)
        G = orbit_count(b, n)
        u = n//G
        if D % 4 == 0:
            assert 4*u <= b
        q = pow(b, n+2, n)
        p = b*q % n
        z = set(range(W)) | {-b*i for i in range(B+1)}
        actual = {((j-B)*p) % n for j in range(B+1)} | {k*q % n for k in range(W)}
        assert actual == {i*q % n for i in z}
        assert len(actual) >= min(u, max(B+1, W))
        assert 2*u > J+2 or len(actual) == u
        counts["rotations"] += 1


def digits_length(P, b):
    h = 0
    while P > 1:
        P //= b
        h += 1
    return h


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rng, stats = Random(320), Counter()
    for base in range(128, 17000):
        parameters(base, rng, stats)
        if base < 650:
            blocks(base, rng, stats)
    print(dict(stats))
