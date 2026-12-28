"""Local identities in MiddleLaunches. No asymptotic threshold is tested."""

from random import Random


def s(x, b):
    assert x >= 0
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


def signed(z, p, b):
    assert -p <= z < p
    return s(z % p, b) + z // p


def phase_check(x, t, a, y, u, d, b):
    assert (x - t + a - y + u - d) % (b - 1) == 0


def pivots(b, rng):
    d = b - 1
    count = 0
    for r in range(2, 8):
        p, q = b**r, b**(r-1)
        c = rng.randrange(-b, b)
        for j in range(1, r):
            size = b**(r-j)
            a = c + 1 - j*d
            for k in [1, d, b + 1, 2*b*b + 1]:
                for z in [-p, -q, -1, 0, 1, q, p-1]:
                    for u in [0, 1, size-1, rng.randrange(size)]:
                        x, t = k*p + z, k*p-size + u
                        assert s(x, b) == s(k, b) + signed(z, p, b)
                        assert s(t, b) == s(k, b)-1+j*d+s(u, b)
                        step = x + s(x, b) + c - s(t, b)
                        assert step-k*p == z + signed(z, p, b) + a - s(u, b)
                        phase_check(x, t, c, z, u, a, b)
                        count += 1
        for i in range(b-2):
            target = (b-i-2)*q
            for y in [0, 1, target-1, rng.randrange(target)]:
                for u in [0, 1, target, rng.randrange(target+1)]:
                    x, t = (i+2)*q+y, i*q+u
                    phase_check(x, t, c, y, u, c+2, b)
                    assert s(x, b)+c-s(t, b) == s(y, b)+c+2-s(u, b)
                    count += 1
        for _ in range(100):
            t, v = rng.randrange(p), rng.randrange(p)
            x = p-1-v
            step = x+s(x, b)+c-s(t, b)
            assert p-1-step == v+s(v, b)-c-s(p-1-t, b)
            i = rng.randrange(1, b)
            u, y = rng.randrange((b-i)*p), rng.randrange((b-i+1)*p)
            x, t = (i-1)*p+y, i*p+u
            phase_check(x, t, c+1, y, u, c, b)
            assert s(x, b)+c+1-s(t, b) == s(y, b)+c-s(u, b)
            count += 2
    return count


def pulse(b):
    d, h = b-1, 2
    m, high = b**h, d*h
    start = min(b-2, 6)
    count = 0
    for l in [0, 1, b]:
        r = (m-1)//d+h+l
        p = b**r
        for j in range(1, 4):
            size = p//b**j
            for gap in [0, 1, b-2]:
                c = -2
                raised, a = c+gap, c+1-d*j
                vstar = gap*b+start
                v = size//m-1-vstar
                assert v > 0
                for i in range(start, 1, -1):
                    prefix = v+start-i
                    cost = raised+i
                    assert d*r+a-1-high-s(prefix, b) == cost
                    for u in [0, 1, m//b, m-2, m-1]:
                        t = prefix*m+u
                        assert 0 <= t < size
                        for w in [-m+1, -1, 0, 1, m-1, m, m+1, m+high]:
                            z = w-m
                            actual = z+signed(z, p, b)+a-s(t, b)+m
                            if w < m:
                                inner = w+signed(w, m, b)+cost-s(u, b)
                            else:
                                f = w-m
                                inner = f+s(f, b)+cost+2-d*l-s(u, b)
                            assert actual == inner
                            phase_check(z, t, a, w, u, cost, b)
                            assert (actual-u-1+cost-1-2*(w-u+cost-1)) % d == 0
                            count += 1
    return count


if __name__ == "__main__":
    rand = Random(223)
    bases = list(range(5, 31)) + [47, 68, 101]
    print("pivot, deficit and prefix cases", sum(pivots(b, rand) for b in bases))
    print("shorter signed clock cases", sum(pulse(b) for b in bases))
