"""Checks of both digit switches with arbitrary additive offsets."""
from collections import Counter
from random import Random


def s(x, b):
    assert x >= 0
    a = 0
    while x:
        x, r = divmod(x, b)
        a += r
    return a


def order(v, b):
    assert v
    n = 0
    while v % b == 0:
        v //= b
        n += 1
    return n


def guard(b, P, max_carry):
    G = 1
    while G <= len(P)*(max_carry+2):
        G *= b
    a = next(x for x in range(G) if all(
        (x+v)//G == (x+v+max_carry)//G for v in P))
    return G, a, [(x+a)//G for x in P]


def switch(b, offsets, chosen, f):
    a = [(-offsets[chosen]+b**v-1) % b**(f+1) for v in (f-1, f)]
    low, high = a
    return (high+1, low), (high, low+1)


def bundle(b, n, rng, counts):
    D = b-1
    P = [rng.randrange(b**(4*n+3)) for _ in range(n)]
    if n > 2:
        P[0] = P[-1]
        P[1] = P[0]+b**rng.randrange(1, 2*n+2)
    G, digit, offsets = guard(b, P, 1)
    bad = {order(abs(x-y), b) for x in offsets for y in offsets if x != y}
    f = next(2*k for k in range(1, n*n+1) if {2*k-1, 2*k}.isdisjoint(bad))
    modulus = G*b**(f+2)
    seen = set()
    total = [0]*n
    for j, a in enumerate(offsets):
        res = a % b**(f+1)
        if res in seen:
            continue
        seen.add(res)
        versions = switch(b, offsets, j, f)
        for i, off in enumerate(P):
            delta = 0
            for pos in range(2):
                incoming = rng.randrange(2)
                z0, z1 = (G*v[pos]+digit+off+incoming for v in versions)
                assert z0//modulus == z1//modulus
                delta += s(z1 % modulus, b)-s(z0 % modulus, b)
            assert delta == (D if offsets[i] % b**(f+1) == res else 0)
            total[i] += delta
            counts["bundle digits"] += 1
    assert total == [D]*n


def one_step(b, n, rng, counts):
    D = b-1
    k = n-1
    words = [0]+[rng.randrange(b**12) for _ in range(k)]
    G, a, offsets = guard(b, words, n*D+2)
    f = 2
    while b**(f-1) <= 2*n*n:
        f += 1
    c = next(v for v in range(b**(f-1)) if all(
        (offsets[i]+(i-k)*D*v-offsets[k]) % b**(f-1)
        for i in range(k)))
    adjusted = [x+i*D*c for i, x in enumerate(offsets)]
    versions = switch(b, adjusted, k, f)
    size = G*b**(f+2)
    B = b**10
    base = b**21
    hi = base*size*b**3
    M = hi*size*b**2
    small = rng.randrange(base)
    d = rng.randrange(base)+(base+hi)*(c*G)
    P = [((base+hi)*(w % size)+rng.randrange(base)) % M for w in words]
    P += [rng.randrange(M)]
    P[0] = 0
    outputs = []
    for v in versions:
        y = small+base*(a+v[0]*G)+hi*(a+v[1]*G)
        prev, digits = [], []
        for i, add in enumerate(P):
            assert sum(digits) < base
            z = (y+add+i*D*d+sum(digits)) % M
            prev.append(z % B)
            digits.append(s(z, b))
        outputs.append((prev, digits))
    (left, x), (right, y) = outputs
    assert left[:k+1] == right[:k+1]
    assert x[:k] == y[:k] and y[k] == x[k]+D
    assert (right[k+1]-left[k+1]) % B == D
    counts["triangular recursions"] += 1


def variation(b, rng, counts):
    D = b-1
    q = rng.randint(1, 6)
    j = rng.randint(8, 24)
    root = b**(j//2)
    M = b**j
    a = [rng.randrange(11) for _ in range(q)]
    X = rng.randrange(2*b**100, b**110)
    d = rng.randint(-root, root)
    def run(x):
        vals = [x+1]
        for off in a:
            vals.append(vals[-1]+s(vals[-1], b)+off)
        R = vals[-1]-x+3
        return vals, R, x-2-R-s(R, b)
    v, R, y = run(X)
    if all(root+q*D*j < t % M < M-root-q*D*j for t in v[:-1]):
        v1, R1, y1 = run(X+d)
        assert abs(v1[-1]-v[-1]-d) <= q*D*j
        if q*D*j < R % M < M-q*D*j:
            assert abs(y1-y-d) <= (q+1)*D*j
            counts["residual variation"] += 1
        counts["ordinary variation"] += 1
    U = rng.randrange(1, 1000)
    v0 = rng.randint(1, b**(j+3))
    assert s(U*b**(j+3)-v0, b) == s(U-1, b)+D*(j+3)-s(v0-1, b)
    counts["upper complement"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    random, stats = Random(146), Counter()
    for b in (2, 3, 4, 6, 10, 15, 21, 91):
        for n in range(1, 14):
            for _ in range(50):
                bundle(b, n, random, stats)
                one_step(b, n, random, stats)
                variation(b, random, stats)
    assert stats["residual variation"] > 1000
    print(dict(stats))
