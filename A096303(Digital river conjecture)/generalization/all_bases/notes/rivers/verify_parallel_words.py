"""Integer checks for ParallelWords. Very large digit positions are symbolic."""
from collections import Counter
from random import Random

from verify_local_targets import digits, F


def direct(b, gen, stats):
    D = b-1
    for _ in range(500):
        delta = gen.randrange(D)
        p = gen.randint(3, 4)
        V = D*b**p
        H = D*b**(b**p+70) if gen.randrange(2) else 0
        C = D if H else 0
        # The position of H is the only very large prefix needed here.
        x = gen.randint(3, 80*D)
        u = x+digits(x, b)+C+delta
        a = D*gen.randint(14, 70)
        w = D*gen.randint(1, 30)
        lam = b**p+w//D
        B = b**lam
        Y = H+x
        # Avoid converting a large power by successive divisions.
        v = Y+C+digits(x, b)+B-1-a+delta
        assert v >= H and v-H < b**(lam+1)
        computed = v+C+digits(v-H, b)+delta-B+1+a
        if u <= a:
            low = u+C+delta-digits(a-u, b)+w
            assert computed == H+V+low
        else:
            low = u+C+delta+1+digits(u-1-a, b)
            assert computed == H+low
        stats["split integers"] += 1

        x = gen.randint(1, b**p//4)
        a = D*((3*b**p)//(4*D))
        assert a % D == 0
        for bit in (0, 1):
            u = x+digits(x, b)+C+D*bit+delta
            assert 0 <= a-u < b**p
            lam = b**p+p
            B = b**lam
            v = H+bit*V+u+B-1-a
            computed = v+C+digits(v-H, b)+delta-B+1+a-V-D*p
            assert computed == H+u+C+delta+D*bit-digits(a-u, b)
            stats["fold integers"] += 1


def code(b, gen, stats):
    D = b-1
    for _ in range(300):
        parts = gen.randint(1, 6)
        pos = [6+40*i for i in range(parts)]
        h = [gen.randrange(2, 32) for i in pos]
        bits = [gen.randrange(2) for i in pos]
        V = sum(bit*D*b**p for bit, p in zip(bits, pos))
        A = sum((b**t-1)*b**p for t, p in zip(h, pos))
        assert A % D == 0
        assert digits(V+A, b) == D*sum(1 if v else t for v, t in zip(bits, h))
        stats["coding integers"] += 1


def symbolic(b, depth, gen, stats):
    D = b-1
    length = 2**depth
    gap = 2*D*20*(depth+1)**2
    M = D*length**3*(depth+10)**2*100
    delta = gen.randrange(D)
    pad = gen.randrange(D)
    states = [([], (j+1)*gap+pad) for j in range(length)]
    for level in range(depth):
        width = length >> level
        w = (width//2)*gap
        a = (length-width//2)*gap+gap//2
        assert a % D == 0
        nxt = []
        idle = gen.randrange(3)
        for j, (word, x) in enumerate(states):
            C = D*sum(word)
            for _ in range(idle):
                x = F(x, b)+C+delta
            u = F(x, b)+C+delta
            bit = int(u <= a)
            assert bit == int(j % width < width//2)
            if bit:
                x = u+C+delta-digits(a-u, b)+w
            else:
                x = u+C+delta+1+digits(u-1-a, b)
            ideal = (length-width//2+1+j % (width//2))*gap
            assert x > 0 and abs(x-ideal) < gap//4
            nxt.append((word+[bit], x))
            stats["all binary splits"] += 1
        states = nxt
    for j, (word, x) in enumerate(states):
        C = D*sum(word)
        x = F(x, b)+C+delta
        alpha = sum(D if bit else M*2**(depth-l-1)
                    for l, bit in enumerate(word))
        x = F(x, b)+alpha+M+delta
        assert abs(x-(j+1)*M) < M//4
        a = 4*M*length
        while word:
            bit = word.pop()
            C = D*sum(word)
            u = F(x, b)+C+D*bit+delta
            x = u+C+delta+D*bit-digits(a-u, b)
            assert x > 0 and abs(x-(j+1)*M) < M//3
            stats["all binary folds"] += 1
        stats["distinct sites"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(189)
    counts = Counter()
    for base in (4, 5, 7, 10, 31, 127):
        if base <= 7:
            direct(base, rng, counts)
        code(base, rng, counts)
        for i in range(1, 11):
            symbolic(base, i, rng, counts)
    print(dict(counts))
