"""Finite identities for PowerAfterHold. No conjectural passage is tested."""
from collections import Counter
from random import Random


def digits(n, b):
    assert n >= 0
    result = 0
    while n:
        n, unit = divmod(n, b)
        result += unit
    return result


def physical_sample(b, rng, counts):
    D = b - 1
    h = rng.randint(7, 32)
    P = b**h
    a = rng.randint(-D, D)
    d = P - D*h - a
    T = P * b**rng.randint(2, 7)
    q = rng.randint(1, D)
    for u in (0, 1, T-1, rng.randrange(T)):
        t = q*T + u
        assert digits(t, b) == q + digits(u, b)
        for v in (P-1, P-2, rng.randrange(P), 0, -1, -2*h):
            X = (t+1)*P - 1 - v
            if v >= 0:
                z = v + digits(v, b) + a - q - digits(u, b)
                hold = int(z >= P)
                v1 = z - hold*P
                if hold:
                    assert 0 <= v1 <= D*h + abs(a)
            else:
                y = -1-v
                y1 = y + digits(y, b) + digits(t+1, b) - D*h - a
                hold, v1 = 0, -1-y1
            t1 = t+1-hold
            X1 = (t1+1)*P - 1 - v1
            assert X1 == X + digits(X, b) + d
            assert (v-u+a-q-1 + X+d) % D == 0
            assert (v1-t1+a-1 - 2*(v-t+a-1)) % D == 0
            counts["hold" if hold else "advance"] += 1
    j = rng.randrange(1, h)
    B = b**j
    for x in (0, B-1, rng.randrange(B)):
        v = P-1-x
        w = v-(P-B)
        assert 0 <= w < B
        assert digits(v, b) == D*(h-j) + digits(w, b)
        counts["initial prefix"] += 1
    for u in (0, B, rng.randrange(b*B)):
        for w in (0, B-1, (b-1)*B-1, rng.randrange((b-1)*B)):
            v = B+w
            assert digits(v, b) == 1 + digits(w, b)
            assert digits(v, b) - digits(T+u, b) == digits(w, b) - digits(u, b)
            counts["leading power"] += 1


def prefix_intervals(b, rng, counts):
    m = rng.randint(3, 10)
    M = b**m
    n = rng.randint(m, m+50)
    U = b**n
    powers = [b**j for j in range(m, n)]
    for V in (0, M-1, M, U-1, U, rng.randrange(U)):
        possible = [p for p in powers if p+M > V]
        assert all(p >= M and 2*p > V for p in possible)
        floor = max(M, V)
        length = 0
        while floor*b <= U:
            floor *= b
            length += 1
        assert len(possible) <= length+2
        counts["time windows"] += 1
    for p in powers[:5]:
        j = p//M
        assert digits(j, b) == 1
        for t in (p, p+M-1, rng.randrange(p, p+M)):
            assert digits(t, b) == 1 + digits(t-p, b)
            counts["translated intervals"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(710), Counter()
    for b in (4, 6, 10, 11, 12, 31, 127, 128, 256, 257, 1009):
        for _ in range(45):
            physical_sample(b, rng, counts)
            prefix_intervals(b, rng, counts)
    assert counts["hold"] and counts["advance"]
    print(dict(counts))
