"""Checks for LinearRows and ExitDigits. No asymptotic cutoff is tested."""

from collections import Counter
from random import Random


def s(x, b):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def step(x, d, b):
    return x+s(x, b)+d


def signed(b, rng, stats):
    D = b-1
    P, h = b**5, 5
    H, Q = D*h, P//b
    m = D
    while m % 2 == 0:
        m //= 2
    for _ in range(400):
        A = rng.randint((4*b+4)//5, b)
        d = P-H-A
        i = rng.randint(1, Q-1)
        t = i-1
        for y in (rng.randrange(P), -rng.randint(1, P)):
            x = i*P-1-y
            assert (y-t+A-1+x+d) % D == 0
            if y < 0:
                new = y+H+A-s(t+1, b)-s(-1-y, b)
                assert ((1+s(t, b)-s(t+1, b)) % D == 0
                        and s(t+1, b) <= 1+s(t, b))
                V = b**3
                if -V <= y:
                    z = y+V
                    assert new+V == z+s(z, b)+A+D*(h-3)-s(t+1, b)
            else:
                new = step(y, A-s(t, b), b)
            assert (i+1)*P-1-new == step(x, d, b)
            assert (new-t+A-2-2*(y-t+A-1)) % D == 0
            stats["physical signs"] += 1
        x = rng.randrange(P)
        assert P-1-step(x, d, b) == H+A-1-step(x, 0, b)
        stats["row zero"] += 1
        if m > 1:
            r = rng.randrange(m)
            j = rng.randrange(Q)
            for k in (0, 1, i, j):
                assert pow(2, Q+1-k, m)*r % m == (
                    pow(2, Q+1, m)*(pow(2, -k, m)*r % m)) % m
                stats["row phases"] += 1


def repetitions(b, rng, stats):
    P = b**5
    Q = P//b
    H = 5*(b-1)
    for _ in range(120):
        A = rng.randint((4*b+4)//5, b)
        d = P-H-A
        i = rng.randrange(Q//2)
        start = i*P+rng.randint(0, P//2)
        x, t, y = start, i, P-1-start % P
        hits, elapsed = 0, 0
        # Here the assigned row in WideLinearRows is i+1.
        for _ in range(60):
            if not -P <= y < P or t >= 3*Q:
                break
            j, v = divmod(t, Q)
            a = A-j
            if y >= 0:
                out = step(y, a-s(v, b), b)
            else:
                out = y+H+a-s(v+1, b)-s(-1-y, b)
            if out >= P:
                y = out-P
                hits += 1
            else:
                y = out
                t += 1
            elapsed += 1
            x = step(x, d, b)
            assert x == (t+1)*P-1-y
            assert (y-t+A-1+x+d) % (b-1) == 0
            assert elapsed == t-i+hits
            stats["ordinary timing"] += 1
        for j in range(3):
            for v in (0, Q-1, rng.randrange(Q)):
                t = j*Q+v
                y = P-1
                new = step(y, A-s(t, b), b)
                assert new >= P
                X = (t+1)*P-1-y
                assert step(X, d, b) == (t+1)*P-1-(new-P)
                assert s(t+1, b) == j+s(v+1, b)
                assert (new-P-t+A-1-2*(y-t+A-1)) % (b-1) == 0
                stats["held clocks"] += 1
        tau = rng.randint(1, Q//2)
        assert 3*Q-tau-i+2 == 3*Q+3-(i+1)-tau


def exit_at(x, d, B, b):
    while x < B:
        x = step(x, d, b)
    return x-B


def ranks(b, stats):
    D = b-1
    for a in range(1, 6):
        for k in range(3, 5):
            B = b**k
            J = a+D*k
            H = J+D
            if H >= B:
                continue
            first = {exit_at(x, a, B, b) for x in range(H)}
            second = {exit_at(x, a+1, B, b) for x in first}
            parent = {exit_at(x, a, B*b, b) for x in range(H)}
            assert len(parent) <= len(second) <= len(first)
            if len(parent) == len(first):
                assert len(second) == len(first)
            if a > D:
                smaller = {exit_at(x, a-D, B*b, b) for x in range(J)}
                assert smaller <= first
                stats["image inclusions"] += 1
            stats["ranks"] += 1


def windows(b, rng, stats):
    D = b-1
    m = D
    while m % 2 == 0:
        m //= 2
    if m == 1:
        return
    ell, x = 1, 2 % m
    while x != 1:
        ell, x = ell+1, 2*x % m
    u, v = 1, 3
    assert b**u > ell
    for _ in range(150):
        h = rng.randrange(6, 20)
        P = b**h
        a, c = rng.randrange(P), rng.randrange(P)
        lag = rng.randrange(ell)
        p = a*b**u
        q = c*b**u+(lag-(c-a)*b**u) % ell
        X = p*P+rng.randrange(b**(h-v))
        Y = q*P+rng.randrange(b**(h-v))
        assert (Y//P-X//P-lag) % ell == 0
        assert max(X % P, Y % P)*b**v < P
        assert pow(2, -q, m)*pow(2, lag, m) % m == pow(2, -p, m)
        stats["zero fields"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rand = Random(60)
    counts = Counter()
    for base in range(3, 43):
        signed(base, rand, counts)
        windows(base, rand, counts)
        if base >= 4:  # The three cell prefixes must not wrap at the end.
            repetitions(base, rand, counts)
        if base < 8:
            ranks(base, counts)
    print(dict(counts))
