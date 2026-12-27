"""Integer checks for the independent ranges used in CarryMask."""
from collections import Counter
from random import Random

from verify_successive_rows import s


def example(b, k, rng, stats):
    p = b**k
    depths = [2*k]
    while depths[-1] < p:
        depths.append(min(p, 2*depths[-1]))
    copies = [max(1, 6-i) for i in range(len(depths))]
    M, previous = 0, None
    for depth, count in zip(depths, copies):
        for _ in range(count):
            pos = 0 if previous is None else previous+depth+k+3
            M += b**pos
            previous = pos
    N, D = b**p, b-1
    U, V = 4*D, 3*D
    fields = [(M, -1), (U, 1), (M*(p+1), 1), (V, -1), (M, -1)]
    Z, base, offset = 0, 1, 0
    for W, sign in fields:
        word = W
        if sign == -1:
            d = 1
            while b**d <= N*b**(p+1)*W+N:
                d += 1
            word = b**d-1-b**(p+1)*W
            offset += D*d
        Z += word*base
        place = 1
        while place <= word*N:
            place *= b
        base *= place
    assert Z % b == D and Z % D == 0
    for j in [*range(1, 3*p), N-1, N, *(rng.randrange(1, N) for _ in range(45))]:
        G = 2*s(j*M, b)-s((1+p)*j*M, b)
        g = 2*s(j, b)-s((1+p)*j, b)
        assert G >= 0 and g >= 0
        if j < p:
            assert G == g == 0
        for i, l in enumerate(depths):
            if j < b**l:
                assert G >= copies[i]*g
                stats["separated"] += 1
            else:
                stats["past padding"] += 1
        assert s(j*Z, b)-offset == s(j*U, b)-s(j*V, b)-G
        stats["packed"] += 1
    for l in range(k+1, k+4):
        cost = sum(2*s(j, b)-s((1+p)*j, b) for j in range(b**l))
        assert 2*b*cost >= (l-k)*D*D*b**l
        stats["overlap average"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts, gen = Counter(), Random(110)
    for base, h in ((4, 2), (5, 2), (6, 2), (9, 1), (10, 1), (15, 1)):
        example(base, h, gen, counts)
    print(dict(counts))
