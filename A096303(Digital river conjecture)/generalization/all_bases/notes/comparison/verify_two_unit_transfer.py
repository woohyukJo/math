"""Exact identities used at a matched cut. The large mesh is symbolic."""

from collections import Counter
from random import Random

from verify_critical_passages import s


def F(x, b):
    return x+s(x,b)


def local(b, rng, counts):
    D = b-1
    W = b**2+b**(b+3)
    k = W//(100*D)
    K = k*D
    assert 4*K < W and s(W,b) == 2
    for _ in range(1000):
        d = rng.randrange(W//D)*D+2
        assert 0 <= d <= W and F(d,b) <= W+2
        counts["progression margins"] += 1
    for _ in range(500):
        S = b**4
        M = rng.randrange(1,b**5)
        origin = M*S
        q = rng.randrange(b)
        r = rng.randrange(q+1)
        y, v = rng.randrange(S), rng.randrange(S)
        z, i = r*S+y, q*S+v
        diff = s(origin+z,b)-s(origin+i,b)
        assert diff >= s(z,b)-s(i,b)
        assert (diff-s(z,b)+s(i,b)) % D == 0
        if diff > s(z,b)-s(i,b):
            counts["strict prefix boosts"] += 1
        counts["ordered prefixes"] += 1
        deficit = rng.randrange(S//2)
        U = rng.randrange(S//2)
        z = -1-deficit
        assert s(U,b)+1 <= s(S+z,b)+s(U-z,b)
        assert s(origin+z,b)-s(origin+i,b) >= 4*D-1-s(deficit,b)-s(i,b)
        counts["negative comparisons"] += 1
        a = rng.randrange(-b//5,b//5+3)
        B = origin
        t = B-1-v
        X = B-1-deficit
        out = F(X,b)+a-s(t,b)
        assert B-1-out == F(deficit,b)-a-s(v,b)
        assert (deficit-v-a+1+X-t+a-1) % D == 0
        n = 4
        while M % b == 0:
            M //= b
            n += 1
        out = F(X,b)+a-s(B+y,b)
        assert B-1-out == F(deficit,b)+1-D*n-a+s(y,b)
        counts["waiting and recovery"] += 1


def clocks(b, rng, counts):
    D = b-1
    Q = b**4
    for _ in range(200):
        v = rng.randrange(2,b-1)
        j = rng.randrange(b-v)
        q = j+v-2
        c = rng.randrange(-b//5,b//5+2)
        C = c+v
        t = rng.randrange((b-q)*Q-1)
        assert C+j-s(q*Q+t,b) == c+2-s(t,b)
        boost = 1+s(t,b)-s(t+1,b)
        assert boost >= 0 and boost % D == 0
        assert C+j-s(q*Q+t+1,b) == c+2-1-s(t,b)+boost
        assert q < j+v and j+v-q == 2
        counts["two remaining cells"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    rand = Random(562)
    for radix in range(5,45):
        local(radix,rand,stats)
        clocks(radix,rand,stats)
    assert stats["strict prefix boosts"]
    print(dict(stats))
