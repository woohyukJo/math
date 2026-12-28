"""Local checks for ShortFastPulse, WideWraps and ExponentBands."""

from random import Random

from verify_inner_rows import digit_sum, inner, outer


def signed(x, r, b):
    return digit_sum(x, b) if x >= 0 else (b-1)*r-1-digit_sum(-1-x, b)


def flags(b, rng):
    s = lambda x: digit_sum(x, b)
    F = lambda x: x+s(x)
    D = b-1
    trials = 0
    for h in (2, 3, 6, 9):
        M = b**h
        H = D*h
        for l in (0, M//(3*D), rng.randrange(M//D+1)):
            r = (M-1)//D+h+l
            for _ in range(60):
                U = b*rng.randrange(1, 100)+rng.randrange(1, b)
                v = rng.choice([0, 1, M-1, rng.randrange(M)])
                t = U*M+v
                A = rng.randrange(-3*b, b+1)
                J = D*r+A-s(U)-H
                assert J == M-1+D*l+A-s(U)
                for w in (0, -1, M-1, M, M+2, rng.randrange(-M+1, M+1)):
                    y = M-1-w
                    x = -1-y
                    # Physical sign convention.
                    assert inner(b, h, l, J, w, v) == M-1-outer(b, r, A, t, y)
                    # Ordinary signed comparison, with no clock change on x >= 0.
                    x1 = x+signed(x, r, b)+A+1-s(t)
                    assert (x-t+A-w+v-J+1) % D == 0
                    w1 = w+signed(w, h, b)+J-s(v) if w < M else (
                        F(w-M)+J+2-D*l-s(v))
                    assert M+x1 == w1
                    assert (w1-v-1+J-1-2*(w-v+J-1)) % D == 0
                    trials += 1
    return trials


def reset(b, rng):
    D = b-1
    s = lambda x: digit_sum(x, b)
    tests = 0
    for h in (8, 12, 18):
        k = 7
        M = b**h
        W = b**(h-k)
        S = b**(h-4)
        assert 2*W < S
        for _ in range(400):
            p = rng.randrange(b**4)
            i = rng.randrange(S)
            a = rng.randrange(-b, b+1)
            w = rng.randrange(-W, 0)
            w1 = w+signed(w, h, b)+a-s(p*S+i)
            z = W+w
            assert w1+W == z+s(z)+D*k-1+a-s(p)-s(i)
            tests += 1
    return tests


def horizons(b, rng):
    tests = 0
    D = b-1
    s = lambda x: digit_sum(x, b)
    for h in (4, 6, 8):
        Q, R = b**(h-1), b**(h-2)
        for _ in range(600):
            J = rng.randrange(5, b//2+1)
            removed = rng.randrange(1+J//4)
            assert (b-J-1)*R+1 < (b-removed)*R
            i1 = rng.randrange(2, b-J)
            i2 = rng.randrange(i1, b-J+1)
            t1, t2 = ((b-removed-i+1)*R for i in (i1, i2))
            assert t1-t2 == (i2-i1)*R and t2//R >= J-removed
            q1, q2 = rng.randrange(3, b), rng.randrange(3, b)
            u1, u2 = ((q-2)*Q-R for q in (q1, q2))
            assert u1-u2 == (q1-q2)*Q
            i = rng.randrange(1, min(b*Q-u1, b*Q-u2))
            assert s(u1+i)-s(u2+i) == q1-q2
            assert s(u1+i-1)-s(u2+i-1) == q1-q2
            tests += 1
    return tests


def bands(b):
    D = b-1
    tests = 0
    for h in range(10, 26):
        M = b**h
        j = (M-1)//D+h
        deltaM = M//(100*b**7*D)
        if deltaM < 60:
            continue
        for l in (0, deltaM//3, deltaM):
            r = j+l
            assert D*r == M-1+D*h+D*l
            assert r < (b*M-1)//D+h+1
            C = -2
            d = 2-C+3*D
            assert (pow(b, r, D)+D*r-C+1-d) % D == 0
            tau, w = 4, b+5
            u = D*r-1-C-w-digit_sum(w, b)-digit_sum(tau, b)
            for k in range(tau-1, 0, -1):
                u += digit_sum(u, b)-C-digit_sum(k-1, b)
            assert (u+d-pow(2, tau, D)*(1-C-tau-w)) % D == 0
            tests += 1
    return tests


if __name__ == "__main__":
    rng = Random(220)
    print("two rules", sum(flags(b, rng) for b in range(3, 16)))
    print("returns", sum(reset(b, rng) for b in range(4, 28)))
    print("horizons", sum(horizons(b, rng) for b in range(12, 51)))
    print("bands and phases", sum(bands(b) for b in range(4, 40)))
