"""Checks for the unwrapped time and the suppression test in CriticalExits."""
from collections import Counter
from random import Random

from verify_successive_rows import s


def clock(b, h, rng, counts):
    P = b**h
    D = b-1
    for a in (-1, 0, 2):
        d = P-D*h-a
        assert d > 0
        for start in (0, 1, P-1, P, 2*P-1, rng.randrange(P)):
            x = start
            i = x//P
            v = (i+1)*P-1-x
            for level in (P, b*P):
                while x < level*P:
                    xnew = x+s(x, b)+d
                    if v >= 0:
                        out = v+s(v, b)+a-s(i, b)
                        counts["positive"] += 1
                    else:
                        y = -1-v
                        out = -1-(y+s(y, b)+s(i+1, b)-D*h-a)
                        counts["negative"] += 1
                    hold = int(out >= P)
                    counts["holds"] += hold
                    ip, vp = i+1-hold, out-hold*P
                    assert xnew == (ip+1)*P-1-vp
                    assert (vp-ip+a-1-2*(v-i+a-1)) % D == 0
                    x, i, v = xnew, ip, vp
                    if not -P <= v < P:
                        counts["stopped at chart edge"] += 1
                        break
                if not -P <= v < P:
                    break
                assert (i == level-1 and v < 0) or i == level
                assert x-level*P == (i+1-level)*P-1-v
                counts["first offsets"] += 1


def prefixes(b, rng, counts):
    D, h = b-1, 7
    P, Q = b**h, b**(h-1)
    a = rng.randrange(-2, 3)
    d = P-D*h-a
    for _ in range(300):
        j = rng.randrange(2, 30)
        T = b**j*P
        k = rng.randrange(1, b-1)
        delta = rng.randrange(b-k)
        r = k+delta
        z = rng.randrange((b-r)*Q)
        t = rng.randrange((b-k)*T)
        assert s(r*Q+z, b)+a-s(k*T+t, b) == s(z, b)+a+delta-s(t, b)
        assert (r*Q+z-k*T-t+a-z+t-a-delta) % D == 0
        small = rng.randrange(P)
        later = rng.randrange(T-T//b)
        assert s((delta+1)*Q+z, b)+a-s(T//b+later, b) == (
            s(z, b)+a+delta-s(later, b))
        counts["matching pivots"] += 2
        r0 = P-1-small
        gain = s(small, b)+a-s(t, b)
        power = b**(h+j+1)
        assert r0-gain == r0+s(r0, b)+D*(j+1)-a-s(power-1-t, b)
        B = P*T
        offset = rng.randrange(B)
        assert s(D*B+offset, b)+d-D == s(offset, b)+d
        assert s(b*B+offset, b)+d-D == s(offset, b)+d-D+1
        counts["reverse and placement"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen, tally = Random(113), Counter()
    for base in (4, 5, 6, 7, 8, 10, 16):
        clock(base, 3, gen, tally)
        prefixes(base, gen, tally)
    print(dict(tally))
