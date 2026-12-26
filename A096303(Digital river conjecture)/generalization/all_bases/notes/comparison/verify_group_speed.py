"""Local checks for GroupSpeed. No asymptotic threshold is computed."""

from collections import Counter
from fractions import Fraction
from random import Random

from verify_critical_passages import s


def retained(q, b, W):
    k, power = 1, b
    while power <= q:
        if q % power < W*k:
            return False
        power *= b
        k += 1
    return True


def carry_bounds(b, W, rng, counts):
    D = b-1
    for _ in range(1000):
        star = rng.randrange(b**6)
        if not retained(star,b,W):
            continue
        for q in (star+rng.randrange(2*b), max(0,star-rng.randrange(3*b)),
                  rng.randrange(star+1)):
            diff = s(q,b)-s(star,b)
            if q < star:
                k = first_difference(q, star, b)
                assert diff <= D*k and W*k <= star-q
                counts["different high digit" if k else "same upper digits"] += 1
                continue
            assert diff <= q-star
        for low in (0, 1, W-1, W, 2*W, 2*W+1):
            a = (b+1)*b**3 + low
            if low < 3*W:
                assert not retained(a,b,W)
                counts["erased rows"] += 1


def first_difference(x, y, b):
    k = 0
    while x//b != y//b:
        k += 1
        x, y = x//b, y//b
    return k


def group(b, T, rng, counts):
    D = b-1
    W = 50*T
    for _ in range(500):
        i0 = rng.randrange(b**2)*b+rng.randrange(b-T)
        a = rng.randrange(-b,2*b)
        x = rng.randrange(b**3, b**4)
        phase = (x-i0+a-1) % D
        inputs = [x]
        phases = []
        for i in range(i0,i0+T):
            phases.append(phase)
            choose = rng.randrange(2) if rng.randrange(6) == 0 else 0
            x += s(x,b)+a-s(i,b)-D*choose
            phase = 2*phase % D
            assert (x-i-1+a-1) % D == phase
            inputs.append(x)
        if x <= inputs[0]:
            continue
        crossed = [q for q in range(inputs[0]//b,(x-1)//b+1) if retained(q,b,W)]
        if not crossed:
            continue
        star = min(crossed,key=lambda q:s(q,b))
        gamma = Fraction(s(star,b)-s(i0,b),b)
        M = max(abs(Fraction(x,b)-star) for x in inputs)
        assert M <= 1+T*(3+max(0,gamma)) + Fraction(T,W)*(M+1)
        assert M <= 2*T*(5+max(0,gamma))
        bound = T+int(M)+2
        assert 3*bound < D
        for k, x in enumerate(inputs[:-1]):
            q, w = divmod(x,b)
            if q < star:
                r = first_difference(q,star,b)
                assert r*W <= star-q
            shift = phases[k]+i0+1-a-star-2*bound
            assert w <= shift % D + 4*bound
            assert (w-(phases[k]+i0+1-a-star+k-(q-star))) % D == 0
            counts["translated digits"] += 1
        counts["positive groups"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    generator = Random(47)
    tally = Counter()
    for base in (1009, 2003, 3000, 6007):
        carry_bounds(base, 300, generator, tally)
        group(base, 7, generator, tally)
    for D in range(9,120):
        for displacement in range(-2,3):
            for w in range(D+1):
                shifted = (w-displacement-4) % D
                assert w <= shifted+8
                tally["wrap checks"] += 1
    print(dict(tally))
