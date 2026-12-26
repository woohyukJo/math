"""Checks for IntermediateCounts. These are integer identities and examples
of the counting lemma, without asymptotic threshold assumptions.
"""

from collections import Counter
from random import Random

from verify_critical_passages import s
from verify_stable_records import signed


def transitions(b, rng, stats):
    n = 3
    B = b**n
    for _ in range(400):
        j = rng.randrange(2, b)
        c = rng.randrange(-b//5, b//5+2)
        z = rng.randrange(-B, B)
        v = rng.randrange(-B, B)
        actual = j*B+z+s(j*B+z,b)+c+1-s(j*B+v,b)
        assert actual-j*B == z+signed(b,n,z)+c+1-signed(b,n,v)
        stats["regular transitions"] += 1
        y, t = rng.randrange((b-j+1)*B), rng.randrange((b-j)*B)
        out = (j-1)*B+y+s((j-1)*B+y,b)+c+1-s(j*B+t,b)
        assert out-(j-1)*B == y+s(y,b)+c-s(t,b)
        assert (y-t+c-1-((j-1)*B+y-j*B-t+c)) % (b-1) == 0
        stats["shifted clocks"] += 1


def count_loss(fn, b, J, extra, stats):
    """Map -1 means low. Distinct paths may share an arbitrary suffix."""
    K = J-extra-6
    assert K > 0
    limit = J-extra-1
    successes = set()
    medium = set()
    wasted = set()
    for start in range(len(fn)):
        word, a = [], 2
        token = start
        while token != -1 and a < b:
            word.append(token)
            token = fn[token]
            a += 1
        if a >= limit:
            successes.add(start)
        if a < limit or a > b-J+2:
            continue
        tail = word[-K:]
        assert len(tail) == K and len(set(tail)) == K
        for i, tag in enumerate(tail):
            after = tag
            for _ in range(K-i):
                assert after != -1
                after = fn[after]
            assert after == -1
        wasted.update(tail)
        # One endpoint per time and last token is an upper bound.
        medium.add((a, tail[-1]))
    assert not successes.intersection(wasted)
    losses = len(fn)-len(successes)
    assert K*len(medium) <= b*losses
    if medium:
        assert losses >= K
        stats["positive losses"] += 1
    stats["partial functions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    source = Random(44)
    for radix in range(4, 31):
        transitions(radix, source, counts)
    for radix, allowance in ((101, 14), (211, 19), (401, 31)):
        for correction in (0, 3, 6):
            # Disjoint chains, repeated cycles and merging branches.
            count_loss(list(range(-1, radix-1)), radix, allowance, correction, counts)
            for _ in range(25):
                graph = [source.randrange(-3, radix) for _ in range(radix)]
                count_loss([max(-1,t) for t in graph], radix, allowance, correction, counts)
    print(dict(counts))
