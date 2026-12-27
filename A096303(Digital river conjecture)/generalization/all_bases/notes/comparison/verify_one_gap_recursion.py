"""Elementary prefix and counting checks for OneGapRecursion.md."""

from random import Random


def digits(x, b):
    assert x >= 0
    v = 0
    while x:
        x, r = divmod(x, b)
        v += r
    return v


def signed(x, b, k):
    assert -b**k <= x < b**k
    return digits(b**k + x, b) - 1


def order(x, b):
    assert x > 0
    k = 0
    while x % b == 0:
        k += 1
        x //= b
    return k


def check_arithmetic(rng):
    samples = 0
    for b in (5, 7, 10, 11, 16, 31, 53, 127):
        d = b - 1
        for _ in range(160):
            n = rng.randrange(10, 30)
            k = rng.randrange(3, n - 1)
            v = b**k
            r = b**(n-1)
            c = rng.randrange(-b, b)
            w = b*v
            scale = v
            for _ in range(k-1):
                h = order(w, b)
                assert h == order(scale, b) + 1
                assert w + scale < d*r
                z = rng.randrange(-2*scale, scale)
                i = rng.randrange(scale)
                assert digits(w + z, b) - digits(w + i, b) == signed(z, b, h) - digits(i, b)
                assert digits(r + w + i, b) == 1 + digits(w + i, b)
                w += scale
                scale //= b

            for cells in (b-1, b-2):
                i = rng.randrange(cells*v)
                assert 1 + digits(i, b) == digits(v + i, b)
                miss = rng.randrange(v)
                x = -1 - miss
                nxt = x + signed(x, b, n+1) + c - digits(i, b)
                last = digits(cells*v - 1 - i, b)
                assert -1 - nxt == miss + digits(miss, b) + cells - c - d*(n+1-k) - last

            # Two shifted, continuing records give the same terminal offset,
            # including the bounded steps after a hit.
            a = rng.randrange(2, b-1)
            tau = rng.randrange(1, min(10, v))
            excess = rng.randrange(min(10, v))
            for j in range(-tau, 0):
                p1 = (b-1)*v
                p2 = (b-a)*v
                delta1 = digits(p1 + excess, b) + c - digits(p1 + j, b)
                delta2 = digits(p2 + excess, b) + c - digits(p2 + j, b)
                assert delta1 == delta2
                excess += delta1
                if abs(excess) >= v:
                    break
            samples += 1
    print(f"{samples} descent, delayed comparison and record samples passed")


def check_interfaces(rng):
    samples = 0
    for u in range(1, 30):
        for b in (5, 7, 9, 12, 17, 31):
            for _ in range(40):
                m = rng.randrange(2, 25)
                # Equal neighboring endpoint functions force an identification.
                rows = [[rng.randrange(4) for _ in range(m)] for _ in range(u)]
                failed = sum(sum(x != y for x, y in zip(row, row[1:])) for row in rows)
                assert sum(len(set(row)) for row in rows) <= u + failed
                # A whole string of successful regular identifications.
                shift = rng.randrange(u)
                bad = {x for x in range(u) if rng.randrange(1, 8) == 1}
                clean = [x for x in range(u)
                         if all((x+i*shift) % u not in bad for i in range(b-1))]
                assert len(clean) >= u - (b-1)*len(bad)
                samples += 1
    print(f"{samples} adjacent-interface counts passed")


if __name__ == "__main__":
    random = Random(3028)
    check_arithmetic(random)
    check_interfaces(random)
