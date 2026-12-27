"""Integer checks for PeriodBound. No numerical cutoff in the radix."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from verify_split_rows import digits as s


def tentative(P, h, b, A, i, y):
    if y >= 0:
        return y+s(y, b)+A-s(i, b)
    return y+(b-1)*h+A-s(i+1, b)-s(-1-y, b)


def clocks(b, rng, counts):
    D = b-1
    for _ in range(420):
        h = rng.randrange(4, 16)
        P, Q, R = b**h, b**(h-1), b**(h-2)
        c = rng.randint(-b//8, b//8)
        v = rng.randint(2, max(2, b//5))
        j1 = rng.randint(4, b-v-3)
        j2 = rng.randint(4, b-v-3)
        q1, q2 = j1+v, j2+v
        A1, A2 = c+q1, c+q2
        T1, T2 = (q1-2)*Q, (q2-2)*Q
        for i in (0, 3*R-1, Q-1, rng.randrange(P-max(T1, T2)-1)):
            for y in (rng.randrange(P), -rng.randint(1, D*h)):
                val = tentative(P, h, b, c+2, i, y)
                assert val == tentative(P, h, b, A1, T1+i, y)
                assert val == tentative(P, h, b, A2, T2+i, y)
                assert (y-i+c+1-(y-T1-i+A1-1)) % D == 0
                counts["shared clocks"] += 1
        i = P-max(T1, T2)-1
        y = rng.randint(P//2, P-1)
        assert tentative(P, h, b, A1, T1+i, y) == tentative(P, h, b, A2, T2+i, y)
        counts["last positive input"] += 1

        y = rng.randrange(P)
        t = rng.randrange(Q)
        assert s(y, b)+A1-s(T1-Q+t, b) == s(y, b)+c+3-s(t, b)
        assert s(y, b)+A1-s(T1+Q+t, b) == s(y, b)+c+1-s(t, b)
        t = rng.randrange(Q-3*R)
        assert s(y, b)+A1-s(T1+3*R+t, b) == s(y, b)+c-1-s(t, b)
        counts["three coefficients"] += 1

        i = T1+rng.randrange(1, 3*R)
        y = P-1-rng.randrange(max(1, b//4))
        w = tentative(P, h, b, A1, i, y)
        if w >= P:
            X = (i+1)*P-1-y
            d = P-D*h-A1
            assert X+s(X, b)+d == (i+1)*P-1-(w-P)
            assert (w-P-i+A1-1-2*(y-i+A1-1)) % D == 0
            counts["held phase"] += 1
        begin = min(P-T1, P-T2)//Q
        end = max(P-T1, P-T2)//Q
        if begin < end:
            time = rng.randrange((end-begin)*Q)
            digit = rng.randint(1, 4*b//5)
            w = rng.randrange((b-digit)*Q)
            assert (s(digit*Q+w, b)+c+2-s(begin*Q+time, b)
                    == s(w, b)+c+2+digit-begin-s(time, b))
            counts["last pivot"] += 1


def counting(data):
    for g in range(1, 90):
        for length in range(1, 120):
            selected = set(range(0, g, length))
            assert len(selected)*length <= g+length
            for start in range(g):
                k = (-start) % g
                if k >= length:
                    k = (-start) % length
                assert k < length and (start+k) % g in selected
            data["cyclic cover"] += 1
    assert F(1, 2)/F(502, 1000) < 1-F(1, 500)
    assert F(507, 1000)*(1-F(1, 10**4)) > F(506, 1000)
    assert F(1, 1000) < F(12, 10000) < F(3, 4)/500
    for i in range(1, 15):
        etas = [F(j, (i+1)*10000) for j in range(1, i+1)]
        for beta in (F(507, 1000), F(3, 5), F(2, 3)):
            pos = [beta*(1-t) for t in etas]
            assert len(set(pos)) == i and min(pos) > F(506, 1000)
            assert all(1-p/beta == t for p, t in zip(pos, etas))
            data["separated exponents"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(140)
    data = Counter()
    for base in (13, 25, 36, 61, 100, 213, 373, 1024):
        clocks(base, gen, data)
    counting(data)
    print(dict(data))
