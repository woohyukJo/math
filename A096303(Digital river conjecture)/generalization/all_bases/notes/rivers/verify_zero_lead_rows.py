"""Checks and the finite orbit test in ZeroLeadRows."""
from collections import Counter
from math import gcd
from random import Random
from verify_single_drift import digits


def cycles(b):
    """Nonzero stable cycles, in doubling order."""
    D = b-1
    used = set()
    for start in range(D & -D, D, D & -D):
        if start in used:
            continue
        c = []
        d = start
        while d not in used:
            used.add(d)
            c.append(d)
            d = 2*d % D
        assert d == start
        yield c


def orbit_count(b, n):
    G = 1
    while (factor := gcd(b, n)) > 1:
        n //= factor
        G *= factor
    return G


def passes(b, cycle, length, low=None):
    """Condition (3) with 'low' denoting the final coefficient."""
    D, n = b-1, len(cycle)
    if low is None:
        low = b//2+3
    A = low+length-1
    G = orbit_count(b, n)
    bad = set(range(G))
    whole, extra = divmod(b-5, n)
    for p in range(length):
        a = A-p
        for t, d in enumerate(cycle):
            if d >= a and 2*d < D+a-1:
                bad.discard((t-p) % G)
        if not bad:
            return True
        rise = [2*d > D and d+3 < a for d in cycle]
        if not any(rise):
            continue
        count = sum(rise)*whole+sum(rise[n-extra:])
        for t in range(n):
            if count >= 4:
                bad.discard((t-p) % G)
            count += rise[t]-rise[t-extra]
        if not bad:
            return True
    return False


def search(b, all_cycles):
    for length in range(1, (39*b)//50+1-(b//2+3)+2):
        if all(passes(b, c, length) for c in all_cycles):
            return length
    raise AssertionError(("No suitable run", b))


def direct(b, c, L):
    D, n = b-1, len(c)
    u = {pow(b, n, n)*i % n for i in range(n)}

    def safe(j, a):
        d = c[j % n]
        if a <= d and 2*d < D+a-1:
            return True
        return sum(2*c[(j-t) % n] > D and c[(j-t) % n]+3 < a
                   for t in range(1, b-4)) >= 4

    return all(any(safe(j+p+t, b//2+3+L-1-p) for p in range(L) for t in u)
               for j in range(orbit_count(b, n)))


def checks(rng, counts):
    for b in range(128, 425):
        D = b-1
        choices = list(cycles(b))
        length = search(b, choices)
        for c in choices:
            n = len(c)
            R = 2*(b-1).bit_length()+2
            assert any(D <= 2*d and 4*d < 3*D for d in c)
            flags = [int(2*d >= D and 4*d < 3*D) for d in c]
            window = sum(flags[j % n] for j in range(R))
            for i, d in enumerate(c):
                assert window > 0
                window += flags[(i+R) % n]-flags[i]
                counts["binary strings"] += 1
            if b < 165 or n < 15:
                for L in {1, length, rng.randint(1, 8)}:
                    assert direct(b, c, L) == passes(b, c, L)
                    counts["direct orbits"] += 1
        for _ in range(25):
            a = rng.randint(b//2+3, 39*b//50+1)
            for d in range(a, D):
                v = D+a-1-d
                if 2*d < D+a-1:
                    assert 2*v > D+a-1
            h = rng.randint(4, 13)
            H, P, Q = D*h, b**h, b**(h-1)
            J = rng.randrange(0, 3*D)
            initial = P-1-J
            p = rng.randrange(b-1)
            A = a+p
            drift = P-H-A
            t = (p+1)*Q
            X = (t+1)*P-1-initial
            # The held input occurs at the following cell's boundary.
            Y = X+digits(b, X)+drift
            y = initial+digits(b, initial)+a-1-P
            assert 0 <= y < 2*H and Y == (t+1)*P-1-y
            counts["boundary holds"] += 1
            if choices:
                c = rng.choice(choices)
                n = len(c)
                g = orbit_count(b, n)
                assert Q % g == 0 or h-1 < n.bit_length()
                Q = b**(n+1)
                i = rng.randrange(n)
                j = rng.randrange(b)
                assert (i+j*(Q+1)) % g == (i+j) % g
                counts["preceding phases"] += 1


def two_hits():
    b = 130
    for n in (1, 2):
        T = b**n
        for diff in (62, -67):
            x = diff+86
            for t in range(T):
                assert x < b*T and x == b*t+diff+(86 if t % 2 == 0 else 43)
                x += digits(b, x)+68-digits(b, t)
            assert x == b*T+diff+86


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rng, counts = Random(312), Counter()
    checks(rng, counts)
    two_hits()
    print(dict(counts))
