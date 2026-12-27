"""Arithmetic checks for LifetimeWindows and OneAboveExits.

The early trials use arbitrary coefficients and test only the clock
identities and the consequences of a common state at a common clock.
"""
from collections import Counter
from random import Random

from verify_weighted_boost import digits as s


def lifetime(b, counts):
    S = b*b
    stop = S*6
    for a in range(-2, 3):
        records = {}
        for start in range(S//2):
            for initial in range(0, 3*S, 5):
                x = initial
                t = start
                while t < S and x >= 0:
                    x += s(x, b)+a-s(t, b)
                    t += 1
                if x < 0:
                    continue
                key = x
                while t < stop and x >= 0:
                    x += s(x, b)+a-s(t, b)
                    t += 1
                value = t if x < 0 else None
                if key in records:
                    assert records[key] == value
                    counts["shared lifetime or survival to cutoff"] += 1
                    if value is not None:
                        counts["shared negative time"] += 1
                records[key] = value


def intervals(gen, counts):
    for _ in range(600):
        H = gen.randrange(400, 25000)
        g = gen.randint(60, H//2)
        step = g//4
        groups = (H+1+step-1)//step
        assert groups <= 6*H/g
        j = gen.randrange(groups)
        h0 = H+step*j
        end = min(2*H, h0+step-1)
        r = h0-g//2
        assert end-g <= r-1 and (h0-r)*3 >= g
        lengths = [gen.randint(h0, end+g) for _ in range(14)]
        W = gen.randint(1, g)
        bad = {h for h in range(h0, end+1)
               if any(h < d <= h+W for d in lengths)}
        covered = set()
        for d in lengths:
            covered.update(range(max(h0, d-W), min(d, end+1)))
        assert bad == covered and len(bad) <= W*len(set(lengths))
        counts["overlapping lifetime windows"] += 1


def translated(b, rng, counts):
    D = b-1
    for _ in range(420):
        h = rng.randint(4, 20)
        P, Q = b**h, b**(h-1)
        T = P*b**rng.randint(1, 12)
        k = rng.randint(1, b-2)
        a = rng.randint(-b, b)
        C = a+rng.randrange(b-k)
        for c in (a, C):
            p = k-1+c-a
            z = rng.randrange((b-p)*Q)
            i = rng.randrange((b-k)*T)
            v = p*Q+z
            t = k*T+i
            assert s(v, b)+a+1-s(t, b) == s(z, b)+c-s(i, b)
            assert (v-t+a-z+i-c+1) % D == 0
            counts["clock and space translation"] += 1
        t = T+rng.randrange((b-1)*T)
        v = rng.choice((P-1, rng.randrange(P)))
        tentative = v+s(v, b)+a+1-s(t, b)
        assert tentative == v+s(v, b)+a-s(t-T, b)
        held = int(tentative >= P)
        X = (t+1)*P-1-v
        d = P-D*h-a-1
        X1 = X+s(X, b)+d
        assert X1 == (t+2-held)*P-1-(tentative-held*P)
        assert d+1-D == P-D*h-(a+D)
        counts["held or ordinary update"] += 1
        counts["holds"] += held


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    data = Counter()
    rng = Random(122)
    intervals(rng, data)
    for base in (4, 5, 6, 7, 9, 10, 17, 61, 10**8+1):
        translated(base, rng, data)
        if base < 10:
            lifetime(base, data)
    assert data["shared negative time"] and data["holds"]
    print(dict(data))
