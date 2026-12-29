"""Scalar certificates for finite strings of fractional parts in DigitProfile."""
from bisect import bisect_right
from fractions import Fraction as Q

from verify_eight_rotations import S, minorant


def interval_grid(unit, depth, parts):
    assert unit % (2**depth*parts) == 0
    return [i*unit//(2**j*parts) for j in range(depth, 0, -1)
            for i in range(parts+(j < depth), 2*parts+1)]


def width_series(B, w1, order=6, depth=16, parts=8, cell_error=20,
                 *, negative_intercept=Q(7, 6)):
    assert S % B == 0
    grid = [0]+interval_grid(S, depth, parts)
    size = len(grid)
    error = (size+1)*cell_error*S//B
    w = -(-w1*S//1)
    # Start each velocity table with the bound M(x) <= negative_intercept+x.
    a, b = negative_intercept.numerator, negative_intercept.denominator
    basic_n = [b*S]*size
    basic_d = [(a+b)*S+b*x for x in grid]
    numer, denom = basic_n.copy(), basic_d.copy()
    widths = [w]
    for j in range(1, order):
        low = minorant(grid, numer, denom)
        new_w = w-low(w)+error+S//B
        assert 0 < new_w < S
        u, count = S, 0
        ns, ds = basic_n.copy(), basic_d.copy()
        for i in range(size-1, 0, -1):
            while low(u)-error > w+grid[i] and count < 10000:
                u = low(u)-error
                count += 1
            if count*ds[i] > (count+1)*ns[i]:
                ns[i], ds[i] = count, count+1
        numer, denom = ns, ds
        w = new_w
        widths.append(w)
    return [Q(x, S) for x in widths], Q(error, S)


def first_hits(B, order=5, depth=24, parts=8, *, initial_gain=None):
    grid = interval_grid(B, depth, parts)
    infinity = 10**18
    times = [infinity]*len(grid)
    result = []
    for j in range(1, order+1):
        if j == 1:
            if initial_gain is None:
                gains = [min(3*x, B)*B//(6*B+min(3*x, B)) for x in grid]
            else:
                gains = [initial_gain(x, B) for x in grid]
        else:
            gains = [0]*len(grid)
            for i, x in enumerate(grid):
                for q in range(i, -1, -1):
                    s, N = grid[q], times[q]
                    if N == infinity:
                        break
                    m = (x-s-1)//N
                    if m > 0:
                        gains[i] = max(gains[i], (x-s)*m//((m+1)*N))
                    if s*64 < x:
                        break
        times = [infinity]*len(grid)
        for i, initial in enumerate(grid):
            if not gains[i]:
                continue
            x, count = initial, 1
            while x < B+initial:
                q = bisect_right(grid, x)-1
                g = gains[q]
                assert g > 0
                nxt = grid[q+1] if q+1 < len(grid) else B+initial
                many = (nxt-x+g-1)//g
                x += many*g
                count += many
            times[i] = count
        for i in range(1, len(grid)):
            times[i] = min(times[i], times[i-1])
        result.append([(s, n) for s, n in zip(grid, times) if n < infinity])
    return result


def activation(B, level, q=2):
    return min((s+q*n+1, s, n) for s, n in level)


def check():
    for p in (28, 30):
        B = 2**p
        tests = first_hits(B)
        r5, r6 = (Q(".00017"), Q(".00070")) if p == 28 else (Q(".00009"), Q(".00026"))
        for j, level in enumerate(tests, 1):
            needed, s, n = activation(B, level)
            assert needed+2 < (r5 if j <= 4 else r6)*B
            assert s > 0 and 2*n < B//10
            for r in (r5, r6):
                first = r-Q(2, B-1)
                assert first/(2+first)/4 > r/10
            print("binary order, level, s numerator, hit time", p, j, s, n)
        for w, j in [(Q(".03"), 5), (Q(".04"), 5),
                     (Q(".14"), 6), (Q(13, 72), 6)]:
            widths, error = width_series(B, w, j)
            assert error+Q(1, B) < Q(".000010")
            if j == 5:
                assert widths[-1] <= Q(38 if p == 28 else 31, 10**6)
            else:
                assert widths[-1] <= Q(318 if p == 28 else 310, 10**6)
            print("seed, ceiling widths in millionths", w,
                  [-(-u*10**6//1) for u in widths])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
