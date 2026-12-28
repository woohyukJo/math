"""Exact upper comparison words for UpperDigit, plus checks on the two counts."""
from collections import Counter
from random import Random

from verify_third_passage import prefix_max


def invariant(b, c, order):
    floor = 25*(b-1)
    cap = 8*b*b
    x = floor
    for _ in range(8):
        old, peak = x, x
        for t in range(b**order):
            x = max(floor, prefix_max(x, b)-c-t//b-t%b)
            if x > cap:
                return False
            peak = max(peak, x)
        if old == x:
            assert peak <= cap
            return True
    return False


def scalar(b, rng, tally):
    D, B = b-1, (3*b+7)//8
    assert 95*b+96*25 < 96*b
    for z0 in (B-3, B+2, b, (9*b+7)//8+2, (5*b+3)//4+2):
        for _ in range(1000):
            d, z = rng.randrange(D), z0
            total = 0
            for j in range(3):
                e = -rng.randrange(b) if j > 0 and rng.randrange(3) == 0 else 0
                alpha, d1 = divmod(2*d+e, D)
                diff = 1+(z+d)//b-alpha
                assert diff >= 0
                d, z = d1, z+diff
                total += diff
                if j == 1:
                    assert total >= 1
                    if z0 >= (5*b+3)//4+2:
                        assert total >= 3
            if z0 >= B+2:
                assert total >= 2
            if z0 >= (9*b+7)//8+2:
                assert total >= 4
            tally["three steps"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    for base in range(11, 4096):
        cost = (3*base+7)//8
        order = next((j for j in (1, 2) if invariant(base, cost, j)), None)
        assert order is not None, base
        stats["order "+str(order)] += 1
    assert (stats["order 1"], stats["order 2"]) == (4076, 9)
    rng = Random(254)
    for base in (4096, 4097, 8191, 10**5+3, 10**9+7):
        scalar(base, rng, stats)
    print(dict(stats))
