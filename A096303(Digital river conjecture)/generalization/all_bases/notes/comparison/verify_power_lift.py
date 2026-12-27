"""Finite checks for PowerLift and TerminalLaunches. No asymptotic tests."""

from fractions import Fraction
from random import Random


def digits(x, b):
    assert x >= 0
    total = 0
    while x:
        x, u = divmod(x, b)
        total += u
    return total


def signed(x, n, b):
    q, u = divmod(x, b**n)
    return q + digits(u, b)


def lift(b):
    D = b-1
    count = 0
    n = 3
    Q = b**n
    for x in range(D*Q):
        assert digits(Q+x, b) == 1+digits(x, b)
    for v in (11, Q//3, Q//2, Q-5):
        for c in (-1, 0, b//2, b, 2*b):
            x, y = v, Q+v
            for t in range(b*Q):
                if not 0 <= x < D*Q:
                    break
                x += digits(x, b)+c+1-digits(t, b)
                y += digits(y, b)+c-digits(t, b)
                assert Q+x == y
                count += 1
    for r in range(Q):
        t = (r*173+73) % (b*Q)
        x = D*Q-1-r
        dx = digits(x, b)+4-digits(t, b)
        assert r-dx == r+digits(r, b)-3-digits(b*Q-1-t, b)
        assert digits(Q-Q//b+r%(Q//b), b) == D+signed(r%(Q//b), n-1, b)
        z = -(r%(Q//b))-1
        assert digits(Q-Q//b+z, b) == D+signed(z, n-1, b)
    a = Fraction(b-1, b)
    assert min(max(a, t-1)/t for t in
               (Fraction(i, b) for i in range(b, b*b+1))) == Fraction(D, 2*b-1)
    return count


def check_early(b, seed):
    D = b-1
    count = 0
    for _ in range(300):
        n = seed.randrange(80, 230)
        Q, H = b**n, D*n
        c = seed.randrange(-2, 4)
        a = c+1
        i = seed.randrange(1, b)
        tau, w = seed.randrange(1, 9), seed.randrange(0, 8*b)
        s = lambda x: digits(x, b)
        F = lambda x: x+s(x)
        x = i*Q+w
        for j in range(tau-1, -1, -1):
            x = F(x)+a-s(i*Q-1-j)
            V = H-2-a-F(w)-s(j) if j == tau-1 else F(V)-a-s(j)
            assert V >= 0 and x == i*Q-1-V
        R = F(V)-H+1-a
        y = x-(i-1)*Q
        y = F(y)+c
        assert y == Q-1-R
        if R >= 0:
            assert F(y)+c-1 == Q+H+a-3-F(R)
            count += 1

        # The separate change of variable with an arbitrary moving prefix.
        z = seed.randrange(1, 5*b**3)
        Y, k = z*Q, s(z)
        X = H-(H+k) % D
        assert (Y+X) % D == 0
        V = X-2-c-F(w)-s(tau-1)
        U = Y+X-2-c-F(w)-s(tau-1)
        for j in range(tau-2, -1, -1):
            V = F(V)+k-c-s(j)
            U = F(U)-c-s(j)
            assert U == Y+V
        r = F(V)+k-X+1-c
        assert r == F(U)-(Y+X)+1-c
        if r >= 0:
            assert (Y+X)+c-3-F(r) == Y+(X+c-3-F(r))
    return count


def release(b):
    D = b-1
    c = -1
    F = lambda x: x+digits(x, b)
    data = {}
    for e in (0, D*176-1, D*444+15, D*615, D*960+1):
        for n in range(125, 251):
            Q = b**n
            w = e
            y = Q-1-e
            hist = []
            q = 0
            while w >= 0:
                assert q < 15
                hist.append(w)
                w = F(w)-D*n-c+digits(q, b)
                y = F(y)+c-digits(q, b)
                assert y == Q-1-w
                q += 1
            v = -1-w
            assert v == q*D*n-e+sum(
                c-digits(j, b)-digits(u, b) for j, u in enumerate(hist))-1
            key = (e, q, v)
            for old, prev in data.get(key, []):
                d = n-old
                for r in range(1, 6):
                    if all(x//b**r == y//b**r for x, y in zip(hist, prev)):
                        assert d <= r
                    margins = [min(x%b**r, b**r-x%b**r) for x in prev[1:]]
                    if all(z > q*D*(d+r) for z in margins):
                        assert d <= r
            data.setdefault(key, []).append((n, hist))
    return sum(len(vals) for vals in data.values())


if __name__ == "__main__":
    seed = Random(208)
    stats = [(lift(b), check_early(b, seed), release(b)) for b in range(4, 16)]
    print("paired steps, two-step releases, moving deficits:",
          [sum(row[j] for row in stats) for j in range(3)])
