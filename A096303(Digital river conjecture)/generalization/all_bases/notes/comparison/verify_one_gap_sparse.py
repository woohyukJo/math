"""Integer identities used in OneGapSparse.md. No density assertion is tested."""

from random import Random


def digits(x, b):
    assert x >= 0
    s = 0
    while x:
        x, r = divmod(x, b)
        s += r
    return s


def full(x, b):
    return x + digits(x, b)


def verify():
    rng = Random(410)
    reflected = 0
    lifted = 0
    for b in (5, 8, 13, 16, 31, 53, 73, 101):
        d = b - 1
        for power in (4, 8, 15, 32):
            height = b**power + power + 1
            y = d*b**power
            h = d*height
            for _ in range(120):
                r = rng.randrange(y)
                assert digits(y-1-r, b) == d-1+d*power-digits(r, b)
                assert full(y-1-r, b) == h-2-full(r, b)
                assert (y-1-r) % d == (-1-r) % d
                c = rng.randrange(-(b//5), b//5+1)
                t = rng.randrange(b**2)
                extra = rng.randrange(-2, 4)
                out = h + d*extra - 2 + c - digits(t, b) - full(r, b)
                assert out == y + d*(power+1+extra) + c - 2 - digits(t, b) - full(r, b)
                reflected += 1

                if power < 8:
                    continue
                tau = rng.randrange(1, 10)
                w = rng.randrange(b**2)
                x = d*rng.randrange(3*b**2, max(3*b**2+1, b**(power//2)))
                v = x - 2 - c - full(w, b) - digits(tau-1, b)
                value = y + x - 2 - c - full(w, b) - digits(tau-1, b)
                for i in range(tau-2, -1, -1):
                    assert 0 <= v < b**power
                    assert y + v == value
                    value = full(value, b) - c - digits(i, b)
                    v = full(v, b) + d - c - digits(i, b)
                big_deficit = full(value, b) - (y+x) + 1 - c
                small_deficit = full(v, b) + d - x + 1 - c
                assert big_deficit == small_deficit
                if small_deficit < 0:
                    continue
                big_start = y + x + c - 3 - full(big_deficit, b)
                low_start = x + c - 3 - full(small_deficit, b)
                assert y + low_start == big_start
                for i in range(2, 10):
                    assert 0 <= low_start < b**power
                    big_start = full(big_start, b) + c - digits(i, b)
                    low_start = full(low_start, b) + d + c - digits(i, b)
                    assert y + low_start == big_start
                lifted += 1
    print(f"{reflected} reflected inputs and {lifted} lifted launch samples passed")



def check_extensions():
    rng = Random(41017)
    rows = 0
    for b in (5, 8, 9, 14, 23, 31):
        d = b - 1
        for _ in range(20):
            q = 2
            c = rng.randrange(-b, b)
            t = rng.randrange(1, b**q)
            i = rng.randrange(t)
            j = t - i
            p = rng.randrange(d)
            v = c - 2 - i - pow(2, i, d) * p
            a = d * rng.randrange(10, 30) + c - 1
            old_next = (c - 3 - i - pow(2, i+1, d)*p) % d + d*rng.randrange(30)
            rhs = old_next + a - digits(i, b)
            assert (rhs - 2*v) % d == 0
            f = (-1-v) % d + d*rng.randrange(20, 30)
            val, temp = 0, j
            while temp % b == 0:
                val += 1
                temp //= b
            length = (rhs + 2 + full(f, b)) // d - val
            w = (b**q - 1)*b**length
            new = j*w - 1 - f
            assert (new-v) % d == 0
            assert full(new, b) == j*w + d*q + rhs
            for multiplier in (1, b-1, b, b+1, b*b-1):
                x = rng.randrange(1000)
                next_x = full(x, b) - a + digits(i, b)
                assert digits(multiplier*w, b) == d*q
                assert full(x + multiplier*w, b) == (
                    next_x + (multiplier-1)*w + a + w + d*q - digits(i, b)
                )
                rows += 1
    print(f"{rows} simultaneous inverse identities passed")



def check_neighbor_offsets():
    rng = Random(9762)
    cases = 0
    for b in (5, 8, 13, 16, 31, 53, 73, 101):
        d = b - 1
        power = 200
        y = d*b**power
        for j in range(-12, 13):
            x = d*(power+1+j)
            c = rng.randrange(-(b//5), b//5 + 1)
            tau = rng.randrange(1, 15)
            w = rng.randrange(5*b)
            v = x - 2*d - 2 - c - full(w, b) - digits(tau-1, b)
            big = y + x - 2*d - 2 - c - full(w, b) - digits(tau-1, b)
            for i in range(tau-2, -1, -1):
                assert 0 <= v < b**power
                assert big == y + v
                big = full(big, b) - 2*d - c - digits(i, b)
                v = full(v, b) - d - c - digits(i, b)
            assert full(big, b) - (y+x) + 1 - c == full(v, b) + d - x + 1 - c
            cases += 1
    print(f"{cases} shifted speed-b launch identities passed")


if __name__ == "__main__":
    verify()
    check_extensions()
    check_neighbor_offsets()
