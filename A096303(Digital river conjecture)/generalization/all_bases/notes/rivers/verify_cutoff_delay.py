"""Local integer identities for CutoffDelay. No large-radix cutoff is used."""
from collections import Counter
from random import Random

from verify_cutoff_maximum import digit_sum


def leading(b, stats):
    maxima = [0]
    D = b-1
    a, B = 0, 1
    for x in range(1, 3600):
        if x >= b*B:
            a += 1
            B *= b
        r = x-B
        maxima.append(max(maxima[-1], x+digit_sum(x, b)))
        H = maxima[x]-x
        assert D*a <= r+H+1
        assert maxima[r]-r <= H-1
        assert digit_sum(r, b)+1 == digit_sum(x, b)
        stats["leading unit"] += 1


def schedules(gen, stats):
    for _ in range(1600):
        d0 = gen.randrange(30, 140)
        d1 = gen.randrange(30, 140)
        width = min(d0, d1)//4
        U = gen.randrange(min(d0, d1)//4)
        Y = gen.randrange(width, 4*d0)
        # Arbitrary nonnegative errors with sum bounded by U.
        visits = {}
        for x in range(width):
            for trial in range(4):
                pos = x
                n = q = accum = 0
                for _ in range(17):
                    visits.setdefault(pos, set()).add((x, n, q))
                    err = gen.randint(0, U-accum)
                    accum += err
                    if pos < Y:
                        n += 1
                        pos += d0+err
                    else:
                        q += 1
                        pos += d1+err
        for z, group in visits.items():
            clocks = {(n, q) for x, n, q in group}
            assert len({n for n, q in clocks}) == len(clocks) <= 2
            if z < Y:
                assert len(clocks) == 1
            for n, q in clocks:
                assert all(0 <= z-x-n*d0-q*d1 <= U for x, p, r in group
                           if (p, r) == (n, q))
            assert len({x for x, n, q in group}) <= 2*(U+1)
            stats["crossing and terminal times"] += 1


def prefixes(gen, stats):
    for b in range(41, 240):
        D = b-1
        for _ in range(80):
            h = gen.randrange(3, 30)
            P = b**h
            H = D*h
            d = P-H-b-3
            k = 2*h+6
            assert d+1+D*(k-1)-(P+H+3*D) == D-3
            assert d+1+D*(k-1) < b**(2*h+2)
            C = gen.randrange(-b//5, b//5)
            j = gen.randrange(1, b//6)
            s = b+3-C-j
            v = 1+b*min(D, s-1)+b*b*max(s-1-D, 0)
            assert 1 < v < b**3 and digit_sum(v, b) == s
            assert digit_sum(v-1, b) == s-1
            i = gen.randrange(j+1)
            assert P-H-d-digit_sum(v+i, b) == C+j-i
            assert (v+j+1)*P*P < b**k
            stats["subblocks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(183)
    total = Counter()
    for base in range(2, 30):
        leading(base, total)
    schedules(rng, total)
    prefixes(rng, total)
    print(dict(total))
