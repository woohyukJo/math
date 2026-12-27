"""Exact checks for CarryCost, using short illustrative scales only."""
from collections import Counter
from math import gcd
from random import Random

from verify_phase_bridge import digits, order, core
from verify_thick_bridges import moebius


def s(b, n):
    assert n >= 0
    return digits(b, n)


def simple(b, n):
    return n+s(b, n)


def cost(b, J, j):
    q = j//J
    return s(b, q)+s(b, j-1-q)-s(b, j-1)


def raw_cost(b, J, p, samples, tally):
    D, N, l = b-1, b**p, 3*p+8
    B = b**l
    C = b**(p+2)
    a = ((B//J-1)//C+1)*C+1
    assert a*J > B
    V = a*(B-1)
    c = 10*p+30
    Vhat = b**c-1-V*b**(p+1)
    assert Vhat % b == D
    for j in samples:
        assert 1 <= j <= N
        q = j//J
        assert q*B < j*a < (q+1)*B
        g = cost(b, J, j)
        assert 0 <= g <= 2*D*p and g % D == 0
        assert s(b, j*V)-D*l == g
        assert s(b, j*Vhat) == D*(c-l)-g
        if j < J:
            assert g == 0
        if J <= j < 2*J:
            assert g == D*order(b, j-1)
        if b*j <= N:
            assert cost(b, J, b*j) == g
        tally["single cost"] += 1


def suffixes(b, J, n, tally):
    D = b-1
    total = qsum = 0
    for j in range(J, n):
        Y = j-J+1
        g = cost(b, J, j)
        total += g
        qsum += s(b, j//J)
        if Y <= J:
            assert total >= D*(Y//b)
        # Dropping endpoints at the high end of the interval.
        assert total >= qsum-(1+Y//J)*D*j.bit_length()
        tally["suffix costs"] += 1


def extension(b, rng, tally):
    D = b-1
    M = b*48
    T = [0]+[D*rng.randint(-7, 7) for _ in range(M)]
    T = [0]+[T[core(b, j)] for j in range(1, M+1)]
    co = {j: sum(moebius(k)*T[j//k] for k in range(1, j+1)
                 if j % k == 0 and gcd(k, b) == 1)
          for j in range(1, M+1) if j % b}

    def cols(values, j):
        u = core(b, j)
        return sum(x for i, x in values.items() if u % i == 0 and gcd(u//i, b) == 1)

    absco = {i: abs(x) for i, x in co.items()}
    S = [0]
    for j in range(1, 4*M+1):
        S.append(S[-1]+cols(absco, j))
        if j <= M:
            assert cols(co, j) == T[j]
    slope = 30*(S[-1]//M+1)
    choices = []
    for j in range(M//2, 3*M//4+1):
        if j % b == 2 and all(S[t]-S[j] <= slope*(t-j)
                              for t in range(j+1, 4*M+1)):
            choices.append(j)
    assert choices
    j0 = rng.choice(choices)
    new = {i: x for i, x in co.items() if i <= j0}
    diff = M*b*D
    new[j0] += diff
    tot = 0
    for j in range(1, 4*M+1):
        out = cols(new, j)
        if j <= j0:
            assert out == T[j]+diff*(j == j0)
        else:
            tot += abs(out)
            assert tot <= slope*(j-j0)+diff*((j-j0)//j0)
        tally["column extension"] += 1


def signed_rule(b, rng, tally):
    D = b-1
    L, p = 18, 4
    H = b**L
    for _ in range(300):
        Z = rng.randrange(1, 1000)*b-1
        j = rng.randrange(1, b**p)
        v = rng.randrange(40)
        W = H*Z
        t = s(b, j*Z)-v
        for r in (rng.randrange(-H+1, 0), -1, 0, rng.randrange(H)):
            if r < 0:
                new = r-1-s(b, -1-r)+D*(L+order(b, j))+t
            else:
                new = simple(b, r)+t
            assert simple(b, j*W+r)-(W+v) == (j-1)*W+new
            assert (new-2*r-t) % D == 0
            tally["physical signed rule"] += 1


def run(b, p, J, tally):
    D, N, A = b-1, b**p, 8*b
    L = 40*p*A
    data = [(cost(b, J, j), order(b, j)) for j in range(N, J-1, -1)]
    for x in (0, N//2, N, 4*D*N):
        r = x
        for g, v in data:
            if r < 0:
                r += D*(L+v)-1-s(b, -1-r)
            else:
                r += s(b, r)
            r -= A*g
            assert abs(r) < b**(p+12)
        assert abs(r) <= 2*D*L
        tally["signed reductions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(88)
    counts = Counter()
    for base in (4, 5, 6, 8, 9, 10, 12, 16, 21):
        for cut in (3, base+2, base**2-1, base**3+1):
            raw_cost(base, cut, 5, [1, cut-1, cut, 2*cut-1, 2*cut, base**5]
                     + [gen.randrange(1, base**5) for _ in range(120)], counts)
            suffixes(base, cut, 6*cut, counts)
        extension(base, gen, counts)
        signed_rule(base, gen, counts)
    for base, p in ((4, 8), (5, 7), (6, 6)):
        run(base, p, base**3-3, counts)
    print(dict(counts))
