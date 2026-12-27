"""Finite loss charges with arbitrary late deletions of first-layer records."""
from collections import Counter
from random import Random
from verify_intermediate_counts import transitions


def branches(rng, stats):
    for _ in range(1400):
        W, n = rng.randrange(1, 14), rng.randrange(2, 61)
        fn = [rng.randrange(-2, n) for _ in range(n)]
        cur = set(range(n))
        counts = [n]
        for k in range(W+1):
            cur = {fn[j] for j in cur if fn[j] >= 0}
            counts.append(len(cur))
        longest = {}
        for i in range(n):
            reach = set()
            k = i
            while k not in reach:
                reach.add(k)
                if fn[k] < 0:
                    longest[k] = max(longest.get(k, 0), len(reach))
                    break
                k = fn[k]
        assert sum(min(t, W) for t in longest.values()) <= n-counts[W]
        assert sum(min(t-1, W) for t in longest.values()) <= counts[1]-counts[W+1]
        stats["partial functions"] += 1


def finite(rng, stats):
    for b in [7, 12, 25, 41, 82]:
        for _ in range(70):
            u = rng.randint(1, b//2)
            W = rng.randrange(1, b//3)
            delay = 22*b+1
            H = rng.randint(2*delay, 3*delay)
            E, U = [], []
            Z1, Z2, tails = [], [], []
            D0 = set(range(u))
            drops = {rng.randrange(H) for _ in range(rng.randint(0, u))}
            N = N0 = rng.randint(1, 500)
            P = P0 = rng.randint(1, 500)
            queue = [0]*delay
            recent = 0
            for t in range(H):
                if t in drops:
                    D0.pop()
                U.append(u+b*u*int(t in drops))
                z = rng.randrange(N+1)
                N += rng.randrange(U[-1]+1)-z
                Z1.append(z)
                E.append(W*U[-1]+b*z)
                # The queue counts the possible contributions from
                # the preceding 22b+1 layers, multiplied by W.
                A = rng.randrange(recent+1)
                tails.append(A)
                recent += E[-1]-queue[t % delay]
                queue[t % delay] = E[-1]
                z2 = rng.randrange(P+1)
                Z2.append(z2)
                P += rng.randint(0, u+(E[-1]+A)//W)-z2
            assert sum(U) <= H*u+b*u*u
            assert sum(Z1) <= N0+sum(U)
            assert sum(E) == W*sum(U)+b*sum(Z1)
            assert sum(tails) <= delay*sum(E)
            assert W*sum(Z2) <= W*(P0+u*H)+(1+delay)*sum(E)
            stats["orders"] += H
            stats["deletions"] += len(drops)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    rng = Random(159)
    for radix in [9, 12, 19, 34, 87]:
        transitions(radix, rng, counts)
    branches(rng, counts)
    finite(rng, counts)
    print(dict(counts))
