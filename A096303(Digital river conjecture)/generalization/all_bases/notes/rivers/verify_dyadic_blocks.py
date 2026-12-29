"""Finite examples of the complete interval tables of DigitBlocks.

This is a functional test of the dyadic construction, separate from the
one-entry performance cache used by digit_blocks.c. Only selected z-slices
are requested. Intervals in a requested slice cover the entire n-axis
specified in the note.
"""
from bisect import bisect_left
from functools import cache
from math import isqrt
from random import Random


class Chart:
    def __init__(self, b, field, a, K, N, size):
        self.b, self.D, self.B = b, b-1, b*b
        self.field, self.a, self.K, self.N = field, a, K, N
        self.size = size
        self.table = cache(self._table)
        assert 128 <= b and 1 <= size <= isqrt(b)
        assert abs(a) <= 2*b and 0 <= K <= b//16 and 2 <= N <= 16*b

    def radius(self, length):
        return 24*self.b+16*(self.size-length)

    def represent(self, length, z):
        w, R = self.radius(length), 16*length+72
        assert abs(z) <= w
        lo = -w
        h = self.b*(z//self.b)
        for p in (h, h+self.b, self.b-self.N):
            if abs(z-p) <= R:
                return z
            if z > p+R:
                lo = max(lo, p+R+1)
        return lo

    def literal(self, length, u, d, n, z):
        # The last field is the largest safe rightward change in n
        # obtained by retaining all thresholds and low quotients.
        b, B, D = self.b, self.B, self.D
        mode, a, K = self.field, self.a, self.K
        room = 10**9
        flags = e = 0

        def T(theta, ceiling):
            nonlocal room
            v = b*z+n+theta-ceiling
            t = -(-v//D)
            room = min(room, D*t-v)
            return t

        for i in range(length):
            h = u+i
            theta = h+1-a+d
            if mode in ("lower25", "lower28"):
                floor = 25*D if mode == "lower25" else 28*D
                e = min(e, max(e-8, T(theta, floor)))
            if mode in ("forward", "suffix"):
                t = T(theta, B-1)
                e = max(e, min(e+8, t))
                if e < t:
                    flags |= 1
                border = (1-a+d+16*B-K*b)//D
                if n+e > border:
                    flags |= 2
                else:
                    room = min(room, border-n-e)
                if mode == "suffix" and e+b-z-int(h != 0) > self.N:
                    flags |= 4
            if mode == "lower_high" and e < T(theta, B-K-1):
                flags |= 8
            if mode == "reverse_high" and e >= T(theta, K-B-1):
                flags |= 16
            r, w = divmod(n+theta+e, b)
            room = min(room, D-w)
            high = (z-e+r)//b
            inc = r+high-int(2*d > D)
            e += max(-8, min(8, inc))
            d = 2*d % D
            next_theta = h+2-a+d
            if mode == "lower_high" and e < T(next_theta, B-K-1):
                flags |= 8
            if mode == "reverse_low" and e < T(next_theta, -1):
                flags |= 32
        assert abs(e) <= 16*length and room >= 0
        return (e, flags), room

    def get(self, length, u, d, z):
        return self.table(length, u, d, self.represent(length, z))

    def _table(self, length, u, d, z):
        assert 0 <= u and u+length <= self.b
        width = self.radius(length)
        ends, values = [], []

        def emit(last, value):
            if values and values[-1] == value:
                ends[-1] = last
            else:
                values.append(value)
                ends.append(last)

        lo = -width
        if length == 1:
            while lo <= width:
                v, room = self.literal(1, u, d, lo, z)
                last = min(width, lo+room)
                emit(last, v)
                lo = last+1
        else:
            a = length//2
            d2 = d*pow(2, a, self.D) % self.D
            E, V = self.get(a, u, d, z)
            i = bisect_left(E, lo)
            while lo <= width:
                end = min(E[i], width)
                e, f = V[i]
                R, W = self.get(length-a, u+a, d2, z-e)
                j = bisect_left(R, lo+e)
                while lo <= end:
                    last = min(end, R[j]-e)
                    assert last >= lo
                    w, g = W[j]
                    emit(last, (e+w, f | g))
                    lo = last+1
                    j += 1
                i += 1
        assert ends[-1] == width
        return ends, values


def test():
    rng = Random(1043109)
    checked, slices = 0, 0
    fields = ("free", "lower25", "lower28", "lower_high",
              "forward", "suffix", "reverse_low", "reverse_high")
    for b, size in ((128, 3), (256, 4), (512, 6), (1021, 8)):
        d = (b-1) & -(b-1)
        for field in fields:
            a, K, N = -b//20, b//32, 5*b+7
            chart = Chart(b, field, a, K, N, size)
            u = rng.choice((0, b//2, b-size))
            bound = chart.radius(size)
            for z in (-b, b, 25, -1, b-N, b//2, b//3, 6*b+1):
                ends, values = chart.get(size, u, d, z)
                probes = [-bound, bound, 0]
                probes.extend(rng.randint(-bound, bound) for _ in range(75))
                probes.extend(ends)
                probes.extend(i+1 for i in ends[:-1])
                for x in probes:
                    actual, _ = chart.literal(size, u, d, x, z)
                    assert actual == values[bisect_left(ends, x)]
                checked += len(probes)
                slices += 1
            chart.table.cache_clear()
    print("Slices", slices, "point and boundary checks", checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    test()
