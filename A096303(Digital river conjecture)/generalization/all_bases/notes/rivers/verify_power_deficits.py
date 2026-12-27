"""Powers of a deficit, phase corrections, and propagation around a cycle."""
from collections import Counter
from itertools import product
from random import Random

from verify_exit_stream import digit_sum


def small_cycles(data):
    # E is an earlier departure. L is an ordinary large offset.
    # 0 denotes an ordinary small offset, and 1..3 are powers.
    for ell in range(2, 8):
        for cycle in product((-2, -1, 0, 1, 2, 3), repeat=ell):
            if not any(v < 0 for v in cycle) or not any(v >= 0 for v in cycle):
                continue
            v = 0 if 0 in cycle else max(cycle)
            i = cycle.index(v)
            steps = 0
            while cycle[(i+1) % ell] == v:
                i = (i+1) % ell
                steps += 1
            assert steps < ell-1
            target = cycle[(i+1) % ell]
            if v == 0:
                assert target in (-2, -1, 1, 2, 3)
                data["small source"] += 1
            else:
                assert target < 0 or 0 < target < v
                data["power source"] += 1


def arithmetic(b, rng, data):
    D = b-1
    m = D//(D & -D)
    for _ in range(230):
        h = rng.randint(30, 110)
        P = b**h
        B = rng.randrange(-b//5, b//5+1)
        coef = B+D-1
        H = D*h
        M = rng.randrange(1, 15)
        t = rng.randint(1, M)
        e = P//b**t + rng.randint(-4*H, 4*H)
        for i in range(t-1):
            S = P//b**(i+1)
            assert 0 < e < S//2
            assert (b-1)*S+(S-1-e) == b*S-1-e
            data["deficit stays fixed"] += 1
        S = P//b**t
        assert abs((b*S-1-e)-(b-1)*S) <= 4*H+1
        k = rng.randrange(1, 7)
        V = b**(h-t-k)
        d = V-D*(h-t-k)-coef
        assert 0 < d <= P-H-B+1-D
        assert (d-2+B) % D == 0
        assert abs(e-b**k*V) <= 4*H
        if m == 1:
            continue
        r, value = 1, 2 % m
        while value != 1:
            r += 1
            value = (2*value) % m
        phase = (e+d) % m
        if b**k % r == 0:
            y = (phase-d) % m
            assert pow(2, -b**k, m)*phase % m == (y+d) % m
            data["order correction"] += 1
        x = rng.randrange(0, 2*H)
        w = rng.randrange(0, 2*H)
        for q, v0 in ((0, x), (1, V-w), (b**k, e)):
            a = w-1 if q == 1 else q*V-1-v0
            u = q-1
            if q == 0:
                v0 += d+digit_sum(v0, b)
                u = 0
                a = V-1-v0
            assert (a-u+coef-1+v0+d) % D == 0
            data["row phases"] += 1


def loss_budget(rng, data):
    for _ in range(300):
        J = rng.randint(100, 3000)
        K = J//20
        M = rng.randint(2, 100)
        u = rng.randint(1, 5)
        size = initial = rng.randint(1, 20)
        affected = set()
        for h in range(1, 501):
            loss = min(size, K+rng.randrange(10)) if rng.randrange(17) == 0 else 0
            size += u-loss
            if loss >= K:
                affected.update(range(h+1, h+M+1))
        assert K*len(affected) <= M*(initial+500*u-size)
        data["height windows"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    rng = Random(136)
    small_cycles(stats)
    loss_budget(rng, stats)
    for b in (4, 5, 7, 10, 13, 17, 28, 45, 169):
        arithmetic(b, rng, stats)
    print(dict(stats))
