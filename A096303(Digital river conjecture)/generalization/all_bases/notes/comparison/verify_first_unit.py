"""Local integer checks for FirstUnitCoefficient. No limit tests."""

from collections import Counter
from random import Random

from verify_critical_passages import s, odd_part


def cells(b, rng, stats):
    D = b-1
    m = odd_part(D)
    for _ in range(500):
        n = rng.randrange(2, 8)
        B = b**n
        c = rng.randrange(1-b//5, 3+b//5)
        t = rng.randrange((b-1)*B)
        x = rng.randrange(b*B)
        out = x+s(x,b)+c+1-s(B+t,b)
        assert out == x+s(x,b)+c-s(t,b)
        assert (x-t+c-1-(x-t-B+c)) % D == 0
        stats["one prefix in time"] += 1
        if b >= 4:
            u = rng.randrange((b-2)*B)
            y = rng.randrange((b-2)*B)
            new = 2*B+y+s(2*B+y,b)+c-s(2*B+u,b)
            assert new-2*B == y+s(y,b)+c-s(u,b)
            stats["two matched prefixes"] += 1

    # A single orbit for all sufficiently high clock translations.
    for p in range(0, D, D//m):
        length, phase = 1, 2*p % D
        while phase != p:
            length += 1
            phase = 2*phase % D
        def orbit(n):
            mul = pow(2, b**n, D)
            result, x = set(), p
            while x not in result:
                result.add(x)
                x = mul*x % D
            assert x == p
            return result
        assert orbit(length) == orbit(length+1)
        stats["stable rotations"] += 1


def finite_empty_test(b, n, height, gap, c, stats):
    # For a finite sample assume only emptiness for a known entry bound.
    # The third cell can start after 2B only with a delayed crossing.
    B = b**n
    ds = [s(x,b) for x in range(b*B+1)]
    def step(x, t):
        return x+ds[x]+c-ds[t]
    for t in range(B+1):
        for x in range(height+1):
            for u in range(t,B):
                x = step(x,u)
                if x < 0:
                    break
                if x >= B:
                    return
            if x >= B-1-gap:
                return
    stats["empty sample lists"] += 1
    seeds = [(0, start) for start in range(2*B)]
    seeds.extend((t, B+v) for t in range(B,2*B)
                 for v in (0, height))
    third = [2*B-2-gap, 2*B-3-gap]
    for t0, start in seeds:
        x, ready = start, True
        for u in range(t0, 2*B):
            if u == B and x > B+height:
                ready = False
                break
            z = step(x,u)
            if z < 0 or (u < B and z >= 2*B):
                ready = False
                break
            if u >= B and x < B and z > B+height:
                ready = False
                break
            if u >= B:
                assert z < 2*B
            x = z
        if not ready:
            continue
        assert x < 2*B-1-gap
        stats["second cell gaps"] += 1
        third.append(x)
    for x in third:
        for u in range(2*B, b*B):
            x = step(x,u)
            if x < 0:
                break
            if x >= 2*B:
                assert (u+1-2*B)*((b-1)*(n+1)+abs(c)) >= gap+2
                stats["delayed third cell"] += 1
                break


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    generator = Random(42)
    for radix in range(4, 45):
        cells(radix, generator, tally)
    for radix in (4, 5, 6, 8, 11, 12, 13, 16):
        for coef in range(-3, 2):
            finite_empty_test(radix, 2, 2*radix, 4, coef, tally)
            finite_empty_test(radix, 2, radix//2, 1, coef, tally)
    assert tally["empty sample lists"] and tally["second cell gaps"]
    assert tally["delayed third cell"]
    print(dict(tally))
