"""Exact checks for the two different allowances in LinearClasses."""

from collections import Counter
from itertools import product
from random import Random


def s(x, b):
    assert x >= 0
    v = 0
    while x:
        x, y = divmod(x, b)
        v += y
    return v


def prefixes(b, rng, stats):
    D = b-1
    B = b**5
    R = B//b
    for _ in range(250):
        k = rng.randrange(3)
        c = rng.randint(-b, b)
        a = c+k
        x = rng.randrange(B)
        t = rng.randrange((k+2)*R, B)
        orig = B+x+s(B+x, b)+a-s(t, b)
        shifted = x+s(x, b)+c-1-s(t-(k+2)*R, b)
        assert orig == B+shifted
        assert (B+x-t+a-1-(x-t+(k+2)*R+c-2)) % D == 0
        stats["first cell shifts"] += 1
        for j in (2, 3):
            d = rng.randrange(j+1, b+1)
            h = rng.randrange((d-j)*B)
            x = (j-1)*B+h
            assert d*B-1-x == B+(d-j)*B-1-h
            stats["fixed horizons"] += 1


def chains(stats):
    for r in range(1, 6):
        for f in product(range(-1, r), repeat=r):
            images = [set(range(r))]
            for _ in range(max(r+2, 7)):
                images.append({f[x] for x in images[-1]}-{-1})
            ends = [x for x in range(r) if f[x] == -1]
            depths = [max(i for i, img in enumerate(images) if x in img)+1
                      for x in ends]
            for k in (1, 2, 4, 6):
                for b in (k+1, k+5):
                    for j in (0, 1):
                        charge = sum(min(i-j, k) for i in depths)
                        outputs = sum(min(i-j, b) for i in depths)
                        assert outputs*k <= b*charge
                        assert charge <= len(images[j])-len(images[k+j])
                        stats["component costs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tally = Counter()
    rand = Random(62)
    for base in range(5, 81):
        prefixes(base, rand, tally)
    chains(tally)
    print(dict(tally))
