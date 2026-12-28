"""TwoDigitPassage. Checks of exact formulas and margins, not a proof by cases."""
from collections import Counter
from fractions import Fraction as Q
from random import Random


def s(x, b):
    v = 0
    assert x >= 0
    while x:
        x, d = divmod(x, b)
        v += d
    return v


def margins(b, out):
    D = b-1
    C = 7*b//16
    r, R = 1+(b+3)//4, 1+(b+2)//3
    lo = (D-1)//2
    limit = max(0, lo-C+5)
    assert limit <= Q(b+79, 16)
    assert (limit+1)//2 <= Q(b, 32)+3
    assert D-C+8+Q(b, 32) < Q(3*b, 4)
    assert C-8-Q(b, 32) >= Q(b, 4)+1
    assert C-5-(limit+1)//2 >= r
    q1, q2, q3 = [(D+k-1)//k for k in (4, 8, 16)]
    for r0 in (r, R):
        G = r0-q1+1+(q1-q2)//2+(q2-q3)//3
        assert q3 >= 4 and G >= r0-Q(D+7, 6)
        loss = max(0, lo-r0-G)
        assert D-r0-G+(loss+1)//2 < Q(3*b, 4)
        assert G-(loss+1)//2 >= (1 if r0 == r else Q(b, 7))
        if r0 == R:
            assert loss == 0
    assert C+D*(Q(b, 32)+7) < Q(15*b*b, 100)
    assert 10*Q(b, 7)-Q(b, 32)-7 > b+3
    assert R-r <= (b+11)//12 and 14+(b+11)//12 < b
    assert (D+C-2)*b > Q(115*b*b, 100)
    assert 2*C+2*(2*C-2).bit_length() <= b+5
    L = Q(7*b, 10)
    assert 2*D*(3*L-2)/(L**2*(L-1)**2) <= Q(20, b*b)
    assert (1-Q(20, b*b))*L**2 > 14*b
    out["margin sets"] += 1


def count_identity(b, rng, out):
    D = b-1
    C = 7*b//16
    for _ in range(250):
        X, u = rng.randrange(-b*b, b*b), rng.randrange(b)
        c, e = rng.randint(-b, 2*b), rng.randrange(3*b)
        m, d = divmod(X-u+c, D)
        z = u-c-m
        S = s(X % (b*b), b)+X//(b*b)
        X1 = X+S+1+c-u+e
        a, d1 = divmod(2*d+e, D)
        m1 = m+a-(z+d)//b-X//(b*b)
        assert X1 == u+1-c+d1+D*m1
        out["signed input"] += 1
        v = rng.randrange(b*b)
        high = rng.randrange(b**2)
        t = high*b+D-u
        v1 = v+s(v, b)-C-s(t, b)-e
        X = b*b-1-v
        c = C-b
        X1 = X+s(X, b)+1+c-u+s(high, b)+e
        assert X1 == b*b-1-v1
        m, d = divmod(-1-v-u+C, D)
        assert X == u-c+d+D*(m+b)
        assert u-c-(m+b) == u-C-m
        out["reversed input"] += 1
        k = rng.randrange(2, 41)
        Y = rng.randrange(1, b)*b**k
        v = rng.randrange(0, min(b**k-1, 3*b*k))
        t = rng.randrange(b**k)
        x, i = Y-1-v, Y-1-t
        assert Y-1-(x+s(x, b)+C-s(i, b)) == v+s(v, b)-C-s(t, b)
        j = rng.randrange(b*b)
        assert Y-1-(x+s(x, b)+C-s(Y+j, b)) == v+s(v, b)+1-D*k-C+s(j, b)
        out["high carry"] += 1


def digit_words(b, rng, out):
    D = b-1
    C = 7*b//16
    for R in ((b+3)//4+1, (b+2)//3+1):
        for d0 in range(D):
            d, z, m = d0, -R, 0
            for _ in range(b):
                e = rng.randrange(D) if rng.randrange(16) == 0 else 0
                a, d1 = divmod(2*d+e, D)
                gain = a-(z+d)//b
                z, d, m = z+1-gain, d1, m+gain
                assert m >= 0
            assert m >= (1 if R == (b+3)//4+1 else Q(b, 7))
            out["complete words"] += 1
    for _ in range(120):
        d = rng.randrange(D)
        m = 0
        for u in range(rng.randrange(b), b):
            z = u-(C-5)-m
            e = rng.randrange(D) if rng.randrange(8) == 0 else 0
            a, d1 = divmod(2*d+e, D)
            m += a-(z+d)//b
            d = d1
            assert m >= -Q(b, 32)-3
            assert C-5+m >= (b+3)//4+1
        out["partial words"] += 1


def paths(b, rng, out):
    D = b-1
    C = 7*b//16
    I = C-2-(b+3)//4
    for t0 in (0, I//2, I):
        for x in (0, 1, b-1, rng.randrange(3*b)):
            for t in range(t0, b*b):
                x += s(x, b)+C-s(t, b)
                assert x >= 0
                if (t+1) % b == 0:
                    assert x >= t+1
                if x >= b*b:
                    break
            assert x >= b*b
            out["ordinary starts"] += 1
    for k in (2, 3, 4, 7, b, b+1, b+21):
        Y = b**k
        # Test some matched waits, including a deliberate fall just before a cut.
        for d in (1, 3, 2*b):
            x = Y
            for t in range(Y-d, Y):
                x += s(x, b)+C-s(t, b)
                assert x >= 0
            for j in range(b*b):
                x += s(x, b)+C-s(Y+j, b)
                if x >= Y+b*b:
                    break
            assert x >= Y+b*b and j+1 < b*b
            out["matched waits"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    result = Counter()
    rng = Random(250)
    for base in list(range(64, 1026))+[2**t+x for t in range(11, 120) for x in (-1, 0, 1)]:
        margins(base, result)
    for base in (64, 65, 66, 71, 72, 73, 85, 127, 128, 129, 164, 256, 300):
        count_identity(base, rng, result)
        digit_words(base, rng, result)
        if base < 130:
            paths(base, rng, result)
    print(dict(result))
