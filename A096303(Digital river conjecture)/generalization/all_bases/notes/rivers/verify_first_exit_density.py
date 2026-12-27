"""Exact overlap, output residue, and cutoff checks for FirstExitDensity."""
from collections import Counter
from fractions import Fraction
from random import Random


def digits(x, b):
    n = 0
    while x:
        x, d = divmod(x, b)
        n += d
    return n


def image(b, n):
    return {x+digits(x, b) for x in range(n)}


def density_interval(b, order):
    """Rational enclosure for the complement of the generated set."""
    D = b-1
    small = image(b, D*order+1)
    x = 0
    for a in range(1, order+1):
        c = sum(D*a-2-u in small for u in small)
        x = x*b+D*c
    z = b**(order+1)
    return Fraction(x, z), Fraction(x+D*(order+1)+1, z)


def overlaps(b, stats):
    D = b-1
    m = D//(D & -D)
    a, B, current = 0, 1, {0}
    while B*b <= 150000:
        nxt = image(b, b*B)
        shifted = {B+1+x for x in current}
        inter = current & shifted
        assert len(inter) == sum(D*a-2-u in current for u in current)
        assert len(nxt) == b*len(current)-D*len(inter)
        counts = Counter(x % m for x in nxt)
        for r in range(m):
            assert m*counts[r]-len(nxt) == m*int(r == 0)-1
            stats["residue identities"] += 1
        if a:
            lo, _ = density_interval(b, a)
            assert lo == 1-Fraction(len(nxt), b*B)
        stats["block overlaps"] += 1
        current = nxt
        a, B = a+1, B*b


def blocks(gen, stats):
    for _ in range(3200):
        b = gen.randrange(2, 26)
        N = gen.randrange(1, 3000)
        e = gen.randint(0, min(N, 130))
        F = [i+digits(i, b) for i in range(N+1)]
        top = max(F)
        x = F.index(top)
        J = e+top-N
        a, B = 1, b
        while B < J:
            a, B = a+1, B*b
        first = [e+F[i] for i in range(0, x+1, B)]
        q = next((i for i, z in enumerate(first) if z > N), None)
        if q is None:
            segments = [(x//B, N+1, N+J)]
            stats["one block"] += 1
        else:
            assert q > 0
            segments = [(q-1, N+1, first[q]-1), (q, first[q], N+J)]
            stats["two blocks"] += 1
        assert sum(hi-lo+1 for _, lo, hi in segments) == J
        offsets = {e+z for z in F if e+z > N}
        cost = (b-1)*a
        residual = J
        for q, lo, hi in segments:
            assert first[q] <= lo
            end = min((q+1)*B-1, x)
            good = min(hi, first[q]+end-q*B)
            residual -= max(0, good-lo+1)
            for z in range(max(0, lo-first[q]), good-first[q]+1):
                out = first[q]+z+digits(z, b)
                assert e+F[q*B+z] == out
                if lo <= out <= good:
                    assert out in offsets
        assert residual <= cost+1
        stats["truncation"] += 1


def decimal():
    scale = 10**38
    left = 9777777778805777777945557777799417577
    lo, hi = density_interval(10, 60)
    assert left < lo*scale < hi*scale < left+1
    assert Fraction(22, 225) < lo
    print("Self-number density in base ten, first 38 decimals")
    print("0."+str(left).zfill(38))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    for base in range(2, 29):
        overlaps(base, counts)
    blocks(Random(182), counts)
    decimal()
    print(dict(counts))
