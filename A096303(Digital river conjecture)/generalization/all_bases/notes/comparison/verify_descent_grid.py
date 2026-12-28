"""Directional speed and drop constants on a fixed grid."""
from fractions import Fraction as Q
from math import floor
from verify_velocity_bounds import positive_counts, drop_counts


def descending_rates():
    n = 24
    last = 3*n
    target = n*15//8
    rates = [max(Q(0), Q(i, n)-1) for i in range(last+1)]
    values = [None, rates[target]]
    for j in range(2, 5):
        out = [Q(0)]*(last+1)
        for i in range(7*n//6, last+1):
            r = Q(0)
            for p in range(1, 81):
                start = r
                for offset in range(n):
                    arg = i-n+offset+floor(n*r)
                    r += rates[min(arg, last)]/n
                    if r >= 1:
                        break
                if r >= 1:
                    out[i] = Q(1, p+1)
                    break
                if r == start:
                    break
            out[i] = max(out[i-1], out[i], Q(i, n)-Q(j+1, 2), sum(rates[i-n:i])/n)
        rates = out
        values.append(rates[target])
    return values


def bounds():
    rates = descending_rates()
    assert rates[1:] == [Q(7, 8), Q(3, 8), Q(1, 5), Q(1, 8)]
    out = drop_counts(positive_counts(), h=4, depth=40, extra=rates)
    assert out[0][32] <= 120
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    drops = bounds()
    print("downward speeds and reciprocal drops")
    for i, (radius, upper) in enumerate([(28, 97), (28, 2165), (24, 56394), (22, 2653943)]):
        assert drops[i][radius] <= upper
        print(i+1, radius, drops[i][radius])
