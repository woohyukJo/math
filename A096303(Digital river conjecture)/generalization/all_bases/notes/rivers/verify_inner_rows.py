"""Exact integer checks of AdvancingWraps and InnerRows, without cutoff claims."""

from random import Random


def digit_sum(x, b):
    assert x >= 0
    s = 0
    while x:
        x, d = divmod(x, b)
        s += d
    return s


def inner(b, h, ell, A, w, t):
    s = lambda v: digit_sum(v, b)
    F = lambda v: v+s(v)
    D, M, H = b-1, b**h, (b-1)*h
    if w < 0:
        return w+H-1-s(-1-w)+A-s(t)
    if w < M:
        return F(w)+A-s(t)
    return F(w-M)+A+1-D*ell-s(t-1) if t else F(w-M)+A+2-D*ell-H


def outer(b, r, A, n, y):
    # The drift is b**r - (b-1)*r - A, row n assigned to the input.
    s = lambda v: digit_sum(v, b)
    if y >= 0:
        return y+s(y)+s(n)-(b-1)*r-A
    return y-s(-1-y)-A+s(n-1)


def local_tests(b, h, ell, rng):
    D, M, H = b-1, b**h, (b-1)*h
    s = lambda v: digit_sum(v, b)
    r = (M-1)//D+h+ell
    assert D*r == M-1+H+D*ell
    A = -D
    star = max(1, D//3)
    C = 0
    vstar = D*b+star
    assert s(vstar) == C+star-A
    # Only use actual starts when this small prefix fits; also test
    # arbitrary reduced inner windows at much larger h without large powers.
    real = r < 3000
    V = b**(r-h)-1-vstar if real else 0
    full = real and V > 0
    count = 0
    for idx in range(star):
        j = star-idx
        U = V+idx if full else b+1+idx
        Aj = C+j
        A0 = A if full else Aj+s(U)+H-D*r
        assert U % b and D*r+A0-s(U)-H == Aj
        if full:
            P = b**r
            d = P-D*r-A0
            high = U*M*P
            assert s(high) == s(U)
        for t in [0, 1, M-1, M//b, rng.randrange(M)]:
            for w in (-H, -1, 0, 1, M//2, M-2, M-1, M, M+1, M+H):
                if 1+w < -M:
                    continue
                y = M-1-w
                n = U*M+t
                w1 = inner(b, h, ell, Aj, w, t)
                y1 = outer(b, r, A0, n, y)
                assert M-1-y1 == w1
                assert (w1-t-1+Aj-1-2*(w-t+Aj-1)) % D == 0
                assert (w-t+Aj-1+n+y+1-A0) % D == 0
                if t == M-1:
                    assert (w1+Aj-2-(w1-M+Aj-1)) % D == 0
                if full:
                    x = n*P+y
                    assert x+s(x)+d == (n+1)*P+y1
                    count += 1
    return count


def full_runs(b, h, ell):
    # Follow every input in one complete small interval through actual wraps.
    D, M = b-1, b**h
    r = (M-1)//D+h+ell
    P = b**r
    A = -D
    star = max(1, D//3)
    V = b**(r-h)-1-D*b-star
    if V <= 0:
        return 0, 0
    N = (V+star)*M
    d = P-D*r-A
    s = lambda v: digit_sum(v, b)
    assert N < P
    total = wraps = 0
    for w0 in range(-h, M+h):
        w = w0
        x = V*M*P+M-1-w
        for i in range(star*M):
            j, t = divmod(i, M)
            if not (-M <= w < M+P//2):
                break
            if w >= M:
                wraps += 1
            w = inner(b, h, ell, star-j, w, t)
            x += s(x)+d
            assert x == (V*M+i+1)*P+M-1-w
            total += 1
    return total, wraps


def phase_tests(rng):
    count = 0
    for b in range(3, 120):
        D = b-1
        m = D
        while m % 2 == 0:
            m //= 2
        if m == 1:
            continue
        period = 1
        while pow(2, period, m) != 1:
            period += 1
        u = period
        for i in range(2, b+1):
            while b % i == 0 and u % i == 0:
                u //= i
        for h in range(9, 16):
            M, Q = b**h, b**(h-1)
            for _ in range(100):
                j1, j2, a1, a2, v = [rng.randrange(1, 100) for _ in range(5)]
                t1 = -j1*M+(j1+v+a1-2)*Q
                t2 = -j2*M+(j2+v+a2-2)*Q
                assert ((t1-t2) % period == 0) == (
                    (a1-a2-D*(j1-j2)) % u == 0)
                count += 1
    return count


if __name__ == "__main__":
    rng = Random(216)
    local = sum(local_tests(b, h, l, rng)
                for b in range(3, 26) for h in (2, 3, 5, 10, 20)
                for l in range(h//10+1))
    runs = [full_runs(b, 2, 0) for b in range(3, 10)]
    print("direct steps", local, "consecutive steps", sum(t[0] for t in runs),
          "wraps", sum(t[1] for t in runs), "phase shifts", phase_tests(rng))
