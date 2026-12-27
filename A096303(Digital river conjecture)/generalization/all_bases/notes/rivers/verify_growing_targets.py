"""Integer checks for ShortRepresentatives, GroupedStarts and GrowingTargets."""
from collections import Counter
from random import Random

from verify_single_drift import digits, length


def compression(b, rng, tally):
    D = b-1
    A = b//2+1
    centers = [1+(A-1)*b**i for i in (1, 3, 6)]
    for base_depth in (28, 50, 92):
        P = b**base_depth
        for _ in range(100):
            z = rng.randrange(-P+1, P)
            cost = (digits(b, z) if z >= 0 else
                    D*base_depth-1-digits(b, -1-z))
            for t in centers:
                assert digits(b, t*P+z)-A == cost
                tally["center shifts"] += 1
        for _ in range(100):
            l = rng.randint(4, base_depth-2)
            Y = b**l
            w = rng.randrange(-Y+1, Y)
            cost = 1+digits(b, w) if w >= 0 else D*l-digits(b, -1-w)
            for t in centers:
                assert digits(b, t*P+Y+w)-A == cost
                tally["pivot shifts"] += 1

    # Evaluate all steps of small sample contractions with the exact
    # digit law, beginning at every possible position within a group.
    for depth in (200, 600):
        P = b**depth
        h = (b*(depth-5*length(b, depth))+D//2)//D
        assert h > 0
        for phase in range(b):
            init = [0, 1, -1, 2*D, -(D*depth), 7*b*D*depth,
                    b**max(1, depth//2)]
            values = list(init)
            for group in range(20):
                before = list(values)
                for step in range(b):
                    j = (phase-step) % b
                    S = -D*h if j else 0
                    values = [
                        y+(digits(b, y) if y >= 0 else
                           D*depth-1-digits(b, -1-y))+S for y in values]
                for old, new in zip(before, values):
                    assert -P < new < P
                    if old > 4*b*D*depth:
                        assert new < old
                    if abs(old) <= 4*b*D*depth:
                        assert abs(new) <= 4*b*D*depth
                    tally["groups"] += 1


def scales(b, rng, tally):
    D = b-1
    for _ in range(500):
        n = rng.randint(20, 90)
        p = rng.randint(n//2+1, n)
        h2 = n+rng.randint(2, 10)
        h1 = h2+rng.randint(3, 9)
        i = rng.randint(0, b-2)
        C = rng.randint(-b//4, b//4)
        d = b**p-D*p-(C+i+D-1)
        dp = b**(p+1)-D*(p+1)-(C+i+D-1)
        exp = lambda h, a: divmod(b**h+D*h-C-i+1-a, D)
        k, r = exp(h1, d)
        kp, rp = exp(h2, dp)
        assert r == rp == 0 and dp-d >= 3
        assert kp+1+(dp-d-2) <= k-1
        assert kp > h1+5 and kp-1 > b**n
        assert 2*(dp+D) < b**h2
        tally["opposite order"] += 1
    for a in range(5, 200):
        n = 110+a
        # eta = 1/a.  J=b^q, n0=floor((q-5)/(1+2 eta)).
        q = n*(a+2)//a+7
        n0 = (q-5)*a//(a+2)
        ceil_exponent = (n0*(a+2)+a-1)//a
        assert n0 <= ceil_exponent and ceil_exponent+1 <= q-3
        assert (a-4)*(a+2) < a*a
        tally["exponent ordering"] += 1


def assignment(b, rng, tally):
    D = b-1
    m = D//(D & -D)
    if m == 1:
        return
    cycle = [1]
    while 2*cycle[-1] % m != 1:
        cycle.append(2*cycle[-1] % m)
    A = (b+1)//2+1
    for _ in range(120):
        p = 9
        P = b**p
        C = rng.randint(-b, b)
        d1 = P-D*p-(C+D-1)
        c = (A-d1) % D+1
        B0 = b**(p+6)
        M = rng.randint(b, b**3)
        f = 2*p+9
        Z = rng.randrange(1, b**4)*D+(-c) % D
        W = b**f*Z
        v = c*B0+A+27*D
        d = d1-digits(b, Z)
        lam, rem = divmod(W+v-d+1, D)
        assert rem == 0 and lam > 0
        e = rng.randint(0, 8)
        N = rng.randrange(100, 501)
        a = rng.randrange(D)
        t = 1+(A-1)*b
        R0 = t*P+(1+A-e-a-t*P) % D
        R = N*c*B0+R0
        assert (d-e-N*W-R-a) % D == 0
        assert (W+c*B0) % D == 0
        for extra in (1, 2):
            target = rng.choice(cycle)
            z = rng.choice(cycle)
            k = next(i for i in range(1, len(cycle)+1)
                     if z*pow(2, N+extra-c*B0//P+M-i, m) % m == target)
            assert pow(2, -k-c*B0//P+M, m)*pow(2, N+extra, m)*z % m == target
            # The final position equals the target representative's phase
            # after correcting for the row. Test both input conventions.
            phase = z*pow(2, N+extra, m) % m
            offset = (M-k)*P
            r = offset+(A-phase*pow(2, -1, m)-offset) % m
            out = v-1-r-digits(b, r)
            assert 0 < out < b**f
            # After the last extra step the residue doubles once.
            assert (out+d1-phase) % m == 0
            assert (out+d1)*pow(2, -k-c*B0//P+M, m) % m == target
            tally["assigned phases"] += 1
        # Verify the drift at a new prefix without writing huge powers.
        v0 = rng.randint(1, b**2)
        s0 = d-e
        assert s0 > digits(b, v0)
        assert d+digits(b, W) == d1
        assert d-1+D*lam == W+v
        direct = W+rng.randrange(v)
        assert 0 <= direct-W < v
        tally["two entry bounds"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    gen = Random(207)
    for base in (4, 6, 7, 8, 10, 12, 15, 20, 27):
        compression(base, gen, counts)
        scales(base, gen, counts)
        assignment(base, gen, counts)
    print(dict(counts))
