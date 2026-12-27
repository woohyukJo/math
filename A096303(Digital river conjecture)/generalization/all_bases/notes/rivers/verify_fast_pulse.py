"""Check the translated last high record and the counting in FastPulse."""
from collections import Counter
from random import Random

from verify_split_rows import digits as s


def coordinates(b, rng, stats):
    D = b-1
    for _ in range(500):
        n = rng.randint(2, 13)
        R = b**n
        Q = b*R
        P = b*Q
        c = rng.randrange(-b//5, b//5)
        J = rng.randint(2, b//2)
        g = c+J
        i = rng.randrange(Q)
        j = rng.randint(2, b-J)
        t = rng.randrange(-R, (b-j+1)*R)
        u = (j-1)*R+t
        w = rng.randrange(Q//20, (b-j+1)*Q)
        v = (j-2)*Q+w
        assert 0 <= u < Q and 0 <= v < P
        # A small negative input clock uses the preceding digit.
        st = s(t % R, b)+t//R if t < 0 else s(t, b)
        assert s(v, b)+g+1-s(u, b) == s(w, b)+g-st
        assert (v-u+g-w+t-g+1) % D == 0
        X = (J+1)*Q + rng.randrange(-Q, (b-J-1)*Q)
        z = X-(J+1)*Q
        assert s(X, b)+c-s(i, b) == s(z % Q, b)+z//Q+g+1-s(i, b)
        assert (X-i+c-1-z+i-g) % D == 0
        stats["two shifts"] += 1
        for r in (0, (b-j)*R, (b-j+1)*R-1):
            assert s((j-1)*R+r, b) == j-1+s(r, b)
            stats["last time digit"] += 1


def loss(rng, stats):
    for _ in range(1800):
        lengths = [rng.randrange(1, 251) for _ in range(rng.randrange(1, 15))]
        K = rng.randrange(7, 60)
        count = sum(min(v, K) for v in lengths)
        long = [v for v in lengths if v >= K+1]
        assert K*len(long) <= count
        M = rng.randint(1, 30)
        allowed = 0
        for r in range(5*M+30):
            # Candidate gap r, at most one unit of rounding per 8 periods.
            inc = ((r+7)//8)*1.05
            if r-inc <= M:
                assert r < 2*M+5
                allowed += 1
        assert allowed <= 2*M+5
        assert allowed*len(long) <= (2*M+5)*count//K
        stats["terminal components"] += 1


def phases(b, rng, stats):
    D = b-1
    for _ in range(200):
        n = rng.randint(3, 9)
        T = b**n
        p = rng.randrange(D)
        for i in range(1, 8):
            assert pow(2, i*T, D)*p % D == pow(pow(2, T, D), i, D)*p % D
            stats["rotations"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(139)
    data = Counter()
    for base in (10, 13, 20, 29, 40, 137, 256, 1024):
        coordinates(base, gen, data)
        phases(base, gen, data)
    loss(gen, data)
    print(dict(data))
