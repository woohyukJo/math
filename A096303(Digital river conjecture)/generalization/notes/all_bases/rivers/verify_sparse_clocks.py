"""Finite checks of identities in the arbitrary-base counting notes.

All comparisons are integer comparisons. These tests do not establish
the asymptotic estimates or the conjecture for arbitrary starts.
"""

from math import gcd


def digits(b, x):
    assert x >= 0
    value = 0
    while x:
        x, last = divmod(x, b)
        value += last
    return value


def iterate(b, e, x, count):
    for _ in range(count):
        x += digits(b, x) + e
    return x


def marked_gaps(b, stop):
    total = 0
    sums = [digits(b, j) for j in range(stop + 1)]
    for p in range(1, 8):
        j = 0
        while j < stop:
            assert sums[j] <= p
            if sums[j] < p:
                assert sums[j+1] <= p
                j += 1
                continue
            power = b
            while j % power == 0:
                power *= b
            end = (j // power + 1) * power
            assert digits(b, end) <= p
            for q in range(j+1, min(end, stop+1)):
                assert sums[q] == p + sums[q-j] > p
                total += 1
            j = end
    return total


def one_carry(b, e, r, g):
    D = b - 1
    m = D
    while m % 2 == 0:
        m //= 2
    targets = {u for u in range(m) if ((2**r-1)*u+g) % m == 0}
    assert bool(targets) == (g % gcd(2**r-1, m) == 0)
    reached = set()
    for residue in range(D):
        if ((2**r-1)*residue+g) % D:
            continue
        d = 32*D+residue
        # Choose all leading digits maximal, except for the top one.
        n, top = divmod(d-e, D)
        prefix = (top+1)*b**n-1
        assert prefix % b and digits(b, prefix) == d-e
        V = iterate(b, d, 0, r+1)
        length, rem = divmod(V-d+1+g+digits(b, g-1), D)
        assert rem == 0 and max(g, V) < b**length
        Y = prefix*b**length
        assert iterate(b, e, Y-g, 1) == iterate(b, e, Y, r+1) == Y+V
        reached.add((Y+e) % m)
    assert reached == targets
    return len(reached)


def clock_rules(b):
    D, h = b-1, 8
    P = b**h
    a = 30*D
    d = P-D*h-a
    N = b*P
    assert d > 0
    for i in (1, 2, b, b**3, P-1, P, N-1):
        for r in (0, 1, P//2, P-1):
            x = i*P-1-r
            assert (i+1)*P-1-iterate(b, d, x, 1) == r+digits(b, r)+a-digits(b, i-1)
            x = i*P+r
            assert iterate(b, d, x, 1)-(i+1)*P == r+digits(b, r)+D-a-digits(b, N-1-i)
    for k in range(28, 40):
        J = D*k+1
        V = 3*b*J
        size = 1
        while size < V+2:
            size *= b
        assert V+size**2*D*(k+1) <= 20*b**7*k**3
        assert 40*b**7*k**3 < b**(k-1)
        if k >= 30:
            assert 2*D*k <= b**(k//4)


def placements(b):
    # Compare (1) of CommonPair with the actual high prefixes.
    D, external = b-1, 3
    for lengths in ((1,), (2, 1), (1, 3, 2), (3, 2, 1, 1)):
        k = 9
        d = 12*D+external
        intervals = [(k, d)]
        for tau in lengths:
            k, d = k+tau, d+1-D*tau
            intervals.append((k, d))
        prefix = (b**(d-external)-1)//D
        location = prefix*b**k
        for i in reversed(range(len(intervals))):
            k, d = intervals[i]
            width = b**k
            assert location == prefix*width
            assert digits(b, prefix)+external == d
            for u in (0, 1, width//2, width-1):
                assert iterate(b, external, location+u, 1) == location+iterate(b, d, u, 1)
            if i > 0:
                prefix = prefix*b**lengths[i-1]-1
                location -= b**intervals[i-1][0]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    marks, classes = 0, 0
    for radix in range(2, 33):
        placements(radix)
        clock_rules(radix)
        marks += marked_gaps(radix, 10000)
        for drift in (0, 3):
            for lag in range(1, 6):
                for gap in range(1, 15):
                    classes += one_carry(radix, drift, lag, gap)
    print("Placements, clock identities and induction constants checked for bases 2 through 32")
    print("Arguments strictly between consecutive marks checked:", marks)
    print("Admissible residue instances realized by one carry:", classes)
