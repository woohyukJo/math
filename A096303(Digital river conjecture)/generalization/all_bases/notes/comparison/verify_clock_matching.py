"""Finite tests of the phase and time alignments in ClockMatching."""
from fractions import Fraction as Q
from math import gcd
from random import Random

B = 2**28
P = 128


def scalar():
    assert Q("4.3")+Q(1, 2)+Q(20, 128) < 6
    for duration in (1, 2, 7, 23):
        for b in range(128, 155):
            for s in range(b):
                assert (duration*b-s) % b == (-s) % b
                if s:
                    assert (duration*b-s) % b == b-s
    assert Q("4.29")+Q("2.8")/P+Q(1000, B)+Q("1.60") < 6
    assert Q("1.27")+Q("1.3")/P+Q(1000, B)+Q("1.60") < Q("2.9")
    for h, k in (("6", "2.8"), ("2.9", "1.3")):
        assert Q(h)/2+Q(1, 4)+Q(3, P) < Q(k)+Q(1, 2)
    assert Q(1, 4)+Q(3, P) < 1
    assert Q(1, 4*P)+Q(3, P*P)+Q(133, B) < Q(".01")


def overlap():
    for m in range(1, 75):
        for n in range(1, 75):
            cuts = sorted(set(range(0, m*n+1, m)) | set(range(0, m*n+1, n)))
            assert len(cuts)-1 == m+n-gcd(m, n)
            assert all(a//m == (z-1)//m and a//n == (z-1)//n
                       for a, z in zip(cuts, cuts[1:]))


def phase_cases():
    rng = Random(251)
    count = 0
    for b in (128, 131, 149, 256, 577):
        D = b-1
        for period in (1, 3, b//3, b//2, b-1, b):
            for _ in range(18):
                a = rng.randrange(-8*b, 8*b+1)  # units 1/(2b)
                num = [rng.randrange(D) for _ in range(period)]
                u, v = rng.randrange(period), rng.randrange(period)
                s = (v-u) % period
                n = rng.randint(1, 3)*b

                def track(A, rotation, sign):
                    y = [rng.randrange(-3*b*b, 3*b*b)]
                    for i in range(n):
                        alpha = num[(rotation+i) % period]
                        # F_i(A+{i/b}-{X}) in units 1/D.
                        x = A*b+2*b*(i % b)-2*(y[-1] % (b*b))
                        t = (D*x+2*alpha*b*b)//(2*D*b*b)
                        inc = 1+alpha-D*t+sign*rng.randrange(b)
                        assert abs(inc) <= 11*b
                        y.append(y[-1]+inc)
                    return y

                x = track(a-period-40, u, 1)
                y = track(a+period+40, v, -1)
                shift = (x[s]-y[0])//(b*b)*b*b
                for i in range(s, n+1):
                    assert (i+u) % period == (i-s+v) % period
                    assert y[i-s]+shift-x[i] <= 22*b
                assert y[-1]-y[n-s]-x[s]+x[0] <= s*b
                assert y[-1]-y[0]-x[-1]+x[0] <= b*b+22*b+s*b
                count += 1
    print("phase-aligned comparisons", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    scalar()
    overlap()
    phase_cases()
