"""Local identities and finite instances of FirstExcursion and TwoSidedRows."""

from random import Random


def digit_sum(x, b):
    assert x >= 0
    s = 0
    while x:
        x, a = divmod(x, b)
        s += a
    return s


def ceildiv(x, y):
    return -((-x)//y)


def word_length(x, b):
    k, u = 0, 1
    while u < x:
        k, u = k+1, u*b
    return k


def test_excursion(b, Z, u):
    # Short synthetic clock lists: the constants for large r are not tested.
    D = b-1
    r = u+17
    R, E, P = b**u, b**(u-4), b**r
    C = D+1
    B = D*r-C
    k = word_length(Z, b)
    s = lambda x: digit_sum(x, b)
    F = lambda x: x+s(x)
    M = 4*D*(r+2)
    J = max(F(x) for x in range(M+1))-M
    assert M < E and R-M > 3*E*b*b
    assert D*(r-u+4)-D*(k+1)-6*D >= J
    assert J+1 <= B
    # Maximizers on every initial interval.
    arg, best = [], 0
    for i in range(R):
        if F(i) >= F(best):
            best = i
        arg.append(best)
    champion = None
    for a in range(Z):
        top = [M]
        while top[-1] < R:
            i = len(top)-1
            top.append(max(M, F(arg[top[-1]])+s(a+i*Z)-C))
        end = a+(len(top)-2)*Z
        if champion is None or end < champion[0]:
            champion = end, a, top
    end, a, top = champion
    N = word_length(end+1, b)
    V = b**(N-2)
    # The largest-gain leading two-digit part contains the desired rise.
    m = len(top)-1
    choices = []
    for j in range(b*b):
        l = min(m, max(0, ceildiv(j*V-a, Z)))
        h = min(m, max(0, ceildiv((j+1)*V-a, Z)))
        choices.append((top[h]-top[l], j, l, h))
    gain, j, l, h = max(choices)
    assert gain > 3*E
    A = ceildiv(top[l], E)*E
    p = [top[h]-A]
    tlist = []
    for i in range(h-1, l-1, -1):
        v = arg[top[i]]
        if v < A or top[i+1] == M:
            break
        p.append(v-A)
        suffix = a+i*Z-j*V
        assert 0 <= suffix < V
        assert p[-2] <= F(p[-1])+s(A)+s(j)+s(suffix)-C
        tlist.append(suffix)
    p.reverse()
    tlist.reverse()
    assert tlist and p[0] <= M and p[-1] >= 2*E
    transfers = 0
    for track in range(Z):
        shift = (V+tlist[0]-track) % Z
        copied = [V+t-shift for t in tlist]
        for c, t in zip(copied, tlist):
            assert 0 < c < b*V and c % Z == track
            assert s(c-1) >= s(t)-D*(k+1)
        # Compare actual updates below the pivot with this same witness.
        for v in (0, E//2, E-1):
            for i, c in enumerate(copied):
                assert p[i]-v <= M
                x = c*P+v-E
                v = F(v)+D*(r-u+4)+s(c-1)-C
                assert F(x)+P*Z-C == (c+Z)*P+v-E
                assert p[i+1]-v <= M
                transfers += 1
                if v >= E:
                    break
            assert v >= E
    return transfers


def test_rows(b, rng):
    D = b-1
    s = lambda x: digit_sum(x, b)
    m = D
    while m % 2 == 0:
        m //= 2
    for _ in range(1000):
        Z = rng.randrange(1, 150)
        r = rng.randrange(12, 60)
        u = rng.randrange(5, r-1)
        P, E = b**r, b**(u-4)
        B = rng.randrange(1, r)
        C = D*r-B
        d = P*Z-C
        L = rng.randrange(1, b**r)
        a, i = L % Z, L//Z
        y = rng.randrange(-E+1, E)
        x = L*P+y
        nxt = x+s(x)+d-(L+Z)*P
        if y < 0:
            w, z = E+y, -1-y
            assert -1-nxt == z+s(z)-B-s(L-1)
            assert E+nxt == w+s(w)+D*(r-u+4)+s(L-1)-C
        else:
            assert nxt == y+s(y)+s(L)-C
        nu = 2*r
        I = ceildiv(b**nu-a, Z)
        j = ceildiv(b**nu-L, Z)
        v = L+j*Z-b**nu
        assert I-i == j and 0 <= v < Z
        assert v == a+I*Z-b**nu
        extra = rng.randrange(1, 60)
        assert b**nu+v+extra*Z == a+(I+extra)*Z
        # A short prefix with an actual carry of chosen length.
        e = rng.randrange(10)
        h = rng.randrange(1, 10)
        lam = rng.randrange(1, 15)
        V = (b**h-1)//D
        U = V*b**lam-1
        S = P*b**nu
        d1, d0 = e+s(V), e+s(U)
        assert d0+1 == d1+D*lam
        assert s(U*S+x)+e == s(x)+d0
        if v*P+y >= 0:
            assert s((U+1)*S+v*P+y)+e == s(v*P+y)+d1
        z = rng.randrange(P)
        assert ((U+1)*S+v*P+z+e) % m == (v*P+z+d1) % m
        assert s((U+1)*S+v*P+z)+e == s(v*P+z)+d1
        t = P//b+1-v
        assert t >= 0
        assert (pow(2, j, m)*pow(2, t, m)) % m == pow(2, j+t, m)


if __name__ == "__main__":
    rng = Random(210)
    for base in range(2, 18):
        test_rows(base, rng)
    tests = [(2, 14), (3, 10), (4, 9), (5, 8)]
    total = sum(test_excursion(b, z, u) for b, u in tests for z in (1, 2, 5))
    print("16000 chart and timing tests, 12 first-excursion tests,", total,
          "copied steps")
