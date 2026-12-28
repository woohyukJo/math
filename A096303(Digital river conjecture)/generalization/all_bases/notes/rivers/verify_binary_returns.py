"""Exact short-range screen and constants for BinaryReturns and AdjacentFast."""
from collections import Counter, deque
from math import log

from verify_half_rows import U, bounds
from verify_short_release import proposal, exp_bounds
from verify_zero_lead_rows import cycles, orbit_count
from fractions import Fraction as F


def interval_length(b):
    # n and r are proposals. The two checks certify the chosen rectangle.
    p = (22*b+99)//100
    r = proposal(p)
    v = r/U
    n = int(log(1+v-v**b)/(-log(v))) - 2
    assert bounds(r, p)[1] < U-r
    assert (U+r-bounds(r, b)[1])*bounds(r, n+2)[0] > U*U
    assert n >= 1 and n+5 <= b
    return n


def possible(b, cycle, count):
    D = b-1
    G = orbit_count(b, len(cycle))
    cap = max(x for x in cycle if 2*x < D)+2
    assert 2*cap-D+1 < 6
    lo, hi = [6]*G, [cap]*G
    for i, x in enumerate(cycle):
        j = i % G
        if x <= cap:
            lo[j] = max(lo[j], x)
        else:
            hi[j] = min(hi[j], 2*x-D+1)
    if count >= G:
        y = 6
        for i in range(2*G):
            y = max(y-1, lo[i % G])
            if y > hi[i % G]:
                return False
        return True

    # In time order the transformed lower bounds are lo[i]+i.
    q = deque()
    start = 0
    for i in range(G+count-1):
        need = lo[i % G]+i
        while q and need >= q[-1][0]:
            q.pop()
        q.append((need, i))
        while q and q[0][0] > hi[i % G]+i:
            start = q.popleft()[1]+1
        if i+1-start >= count:
            return True
    return False


def margins():
    assert exp_bounds(F(6932, 10000))[0] > 2
    assert exp_bounds(F(65, 100))[1] < F(192, 100)
    assert exp_bounds(F(2, 10))[1]**5 < 3
    assert 17*17*144 < 65535
    assert (F(3, 2)*17**2+24*17+3)*16*F(6932, 10000)/(F(22,100)*65536) < F(65,100)
    for b in range(128, 4097):
        n, a = max(24, 1+(b-1).bit_length()), b//2
        D, t = b-1, (b+7)//8+2
        assert D*n+a+1+t*(2*D+a+1) < b*b
        assert 85*24*D*t > 100*(2*b*b+b)
        assert 21*b*D > 400*(6*b+b//2)
        assert 7*D+12 >= 12*(6+b//2)
        assert 9*b*D > 400*(2*b+3)
        assert (7*b*38)**25 < 4**25*b**51
    assert (2**17*3//2) > 144*18**2


def check():
    stats = Counter()
    extra = {}
    for b in range(128, 4096):
        n = interval_length(b)
        for c in cycles(b):
            stats["cycles"] += 1
            if not possible(b, c, n):
                stats["excluded"] += 1
                continue
            y = min(c)
            if sum(2*x < b-1 for x in c) == 1:
                stats["one low"] += 1
            elif y <= 2 and (b-1) % y == 0 and (b-1)//y-1 == 2**(len(c)//2):
                stats["signed powers"] += 1
            else:
                assert orbit_count(b, len(c)) == len(c) > n
                stats["other"] += 1
                extra.setdefault((b, len(c)), []).append(y)
    print(dict(stats))
    for key, labels in sorted(extra.items()):
        print(key, labels)
    return extra


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    margins()
    check()
