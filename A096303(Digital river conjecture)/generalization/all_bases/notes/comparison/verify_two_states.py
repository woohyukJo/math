"""Exact digit algebra and short examples for TwoStates; no height extrapolation."""

from collections import Counter
from math import gcd
from fractions import Fraction
from random import Random


def s(x, b):
    assert x >= 0
    value = 0
    while x:
        x, digit = divmod(x, b)
        value += digit
    return value


def phases(b, start):
    cycle = [start]
    x = 2*start % (b-1)
    while x != start:
        cycle.append(x)
        x = 2*x % (b-1)
    return cycle


def check_formula(b, rng, counts):
    D = b-1
    for _ in range(150):
        a = rng.randrange(1, b)
        i = rng.randrange(1, b**7)
        if rng.choice((True, False)):
            i = rng.randrange(1, b)*b**rng.randint(1, 6)+rng.randint(-2, 2)
        m = rng.randint(-b**2, b**2)
        d = rng.randrange(D)
        delta = b-a
        x = b*i+delta+d+D*m
        if x < 0:
            continue
        k = (delta+d-m)//b
        j = i+m+k
        assert j == x//b
        change = 0
        t = b
        while t <= max(i, j):
            change += j//t-i//t
            t *= b
        out = m+2*d//D-k-change
        assert x+s(x, b)+a-s(i, b) == b*(i+1)+delta+(2*d % D)+D*out
        counts["count identity"] += 1


def model(b, a, n, cycle):
    D = b-1
    S = b**n
    t = len(cycle)
    period = t//gcd(t, b)
    assert 2*period <= b

    def phase(i):
        return cycle[i % t]

    def high(i):
        return 2*phase(i) >= D

    choice = (0, -1)
    for j in range(1, period+1):
        i = S-j*b
        if not high(i):
            choice = (0,)
            break
        if high(i-1):
            choice = (-1,)
            break
    ans = []
    for m in choice:
        if m == 0 and high(S-1):
            ans.append((1, phase(S-1)-a))
        else:
            ans.append((0, b-a+phase(S)+D*m))
    return set(ans)


def terminal(b, cycle, a, n, initial, counts):
    D = b-1
    S = b**n
    P = b*S
    move = P-D*(n+1)-a
    x = b-a+cycle[0]+D*initial
    answer = model(b, a, n, cycle)
    X = P-1-x
    for i in range(S):
        assert 0 <= x < P and X == (i+1)*P-1-x
        m, rest = divmod(x-b*i-(b-a)-cycle[i % len(cycle)], D)
        assert rest == 0
        if i == S-1:
            assert m in (-1, 0)
        X += s(X, b)+move
        x += s(x, b)+a-s(i, b)
        if x >= P:
            break
    lead, w = S-i-1, x-P
    assert (lead, w) in answer, (b, cycle, a, lead, w, answer)
    assert X == (S-lead)*P-1-w
    if w >= 0:
        assert X < S*P
        X += s(X, b)+move
        assert X-S*P == (1-lead)*P+D*n-1-lead-a-w-s(w, b)
        counts["early" if lead else "deadline hit"] += 1
    else:
        assert lead == 0 and X-S*P == -1-w >= 0
        counts["miss"] += 1
    if len(answer) == 2:
        counts["two choices"] += 1
    return lead, w


def examples(b, rng, counts):
    D, odd = b-1, b-1
    while odd % 2 == 0:
        odd //= 2
    if odd == 1:
        return
    for _ in range(5):
        c = phases(b, rng.randrange(1, odd)*(D//odd))
        lo = max(x for x in c if 2*x < D)
        hi = min(x for x in c if 2*x > D)
        if hi-lo < 13:
            continue
        a = rng.randint(lo+6, hi-6)
        # Artificially small exponents, with the count already in the interior.
        for initial in (0, 1, 3):
            terminal(b, c, a, 2, initial, counts)
        if b < 54:
            terminal(b, c, a, 3, 0, counts)


def parallel(b, counts):
    a = b//2
    D = b-1
    c = [2*D//3, D//3]
    ans = {terminal(b, c, a, 2, n, counts) for n in (-1, 0)}
    assert len(ans) == 2
    for i in range(b**2):
        x = b*i+(b-a)+c[i % 2]
        y = x-D
        assert s(x, b) == s(y, b)
        assert x+s(x, b)+a-s(i, b) == b*(i+1)+(b-a)+c[(i+1) % 2]
        counts["parallel steps"] += 1


def progressions(b, counts):
    D = b-1
    for a in (b//3, b//2, 2*b//3):
        n = (b*b-D+1+a+D+2*(D-a))*pow(D, -1, b**3) % b**3 + b**3
        for d in range(max(D//2+1, a), D):
            w = d+1-a
            z = D*n-1-a-D-2*w
            assert s(w+D, b) == w
            assert z == D*n-1-a-(w+D)-s(w+D, b)
            assert b*b-D <= z % (b**3) < b*b
            assert z+D+s(z+D, b) == z+s(z, b)
            counts["progression folds"] += 1


def second_cell(b, rng, counts):
    D = b-1
    n = 6
    H, Q, P = D*(n+1), b**n, b**(n+1)
    for _ in range(8):
        a = rng.randrange(1, b)
        d = P-H-a
        u = rng.randrange(1, b)
        y = P-u
        x = (Q+1)*P-1-y
        Y = P-u+H-s(u-1, b)+a-1
        assert P <= Y < 2*P
        assert x+s(x, b)+d == (Q+1)*P-1-(Y-P)
        counts["boundary repetitions"] += 1
        odd = D
        while odd % 2 == 0:
            odd //= 2
        if odd == 1:
            continue
        c = phases(b, D//odd*rng.randrange(1, odd))
        t = len(c)
        def dual(first):
            return all(2*c[(first+i*b-1) % t] < D < 2*c[(first+i*b) % t]
                       for i in range(t//gcd(t,b)))
        assert not (dual(0) and dual((Q+1) % t))
        counts["consecutive dual tests"] += 1


def angles(counts):
    for den in range(3, 80, 2):
        b = den+1
        seen = set()
        for num in range(1, den):
            if num in seen:
                continue
            orbit = sorted(phases(b, num))
            seen.update(orbit)
            size = len(orbit)
            low = max(d for d in orbit if 2*d < den)
            j = orbit.index(low)
            mu = Fraction(sum(orbit), size*den)
            assert mu == Fraction(size-j-1, size)
            peak = max(1-Fraction(d, den)+mu-Fraction(size-i-1, size)
                       for i, d in enumerate(orbit))
            criterion = all((d-low)*size >= (i-j)*den for i, d in enumerate(orbit))
            assert (peak+Fraction(low, den) == 1) == criterion
            counts["angular tests"] += 1
            # Embed the same phases in a larger digit set to check the pivot.
            D = den*500
            base = D+1
            j0 = low*500+30-3
            assert 1 <= j0 < base
            Q = base**3
            for x in (0, 1, Q-1, (base-j0)*Q-1):
                assert s(j0*Q+x, base)+3 == s(x, base)+low*500+30
                counts["spatial shifts"] += 1
    for size in range(2, 65):
        den = 2**size-1
        lo = 2**(size-2)
        good = all(size*(2**i-lo) >= den*(i-size+2) for i in range(size))
        assert good == (4 <= size <= 7)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(72)
    tally = Counter()
    for base in range(7, 101):
        check_formula(base, rng, tally)
        progressions(base, tally)
        second_cell(base, rng, tally)
        if base >= 30:
            examples(base, rng, tally)
        if base >= 10 and base % 6 == 4:
            parallel(base, tally)
    angles(tally)
    print(dict(tally))
