"""Exact identities for PositiveWraps, NestedHolds and FastReduction.

These checks concern clocks, signed digits, phase shifts and integer bounds.
They do not give a finite starting base for any asymptotic theorem.
"""

from math import gcd
from random import Random

from verify_inner_rows import digit_sum as s


def wrap(b, h, k, w, a, i, L, flag):
    f = w-k*b**h
    if f < 0:
        return w+s(w, b)+a-s(i, b)
    if flag:
        return f+s(f, b)+a+L-s(i, b)
    if i:
        return f+s(f, b)+a+L-1-s(i-1, b)
    return f+s(f, b)+a+L-(b-1)*h


def clock_checks(b, rng):
    # Compare both clocks using literal powers at small exponents.
    h, d = 1, b-1
    m = b**h
    counts = [0, 0]
    for k in [3*b//10, 31*b//100, 4*b//5]:
        y = k*m
        for L in [(2*k) % d, (2*k) % d + d]:
            r = h+(y+k-L)//d
            assert d*r == d*h+k+y-L
            if r < 4:
                continue
            q = b**(r-1)
            a = 2-b//32
            for flag in [0, 1]:
                for v in range(min(5, b-2)):
                    prefix = q//m-1-v
                    cap = d*r-d*h-k+1-flag+a-s(prefix, b)
                    assert cap == b+a-k-flag+v
                    for i in [0, 1, m-1, rng.randrange(m)]:
                        t = prefix*m+i-1+flag
                        for w in [0, 1, y-1, y, y+2*d*h, rng.randrange(y)]:
                            z = w-y
                            if z < 0:
                                after = z+d*r-flag+a-s(-1-z, b)-s(t+1-flag, b)
                            else:
                                after = z+s(z, b)+a-s(t, b)
                            result = wrap(b, h, k, w, cap, i, L, flag)
                            assert after+y == result
                            phase = z-t+a-1
                            assert (phase-w+i-cap+1) % d == 0
                            assert (result-(i+1)+cap-1-2*phase) % d == 0
                            counts[flag] += 1
            for w in [1, m, y-1, rng.randrange(y)]:
                z = w-y
                assert z+d*r+a-s(-1-z, b)-s(q, b) == w+s(w, b)-L+a
    return counts


def bands(b, h):
    m, d = b**h, b-1
    blocks, count, last = 0, 0, 0
    for k in range((76*b+99)//100, 86*b//100+1):
        base = d*h+k+k*m
        lo = (base-9*m//1000+d-1)//d
        hi = (base-(8*m+999)//1000)//d
        assert lo <= hi and 75*m <= 100*lo and 100*hi <= 88*m
        assert lo > last
        last = hi
        for r in [lo, (lo+hi)//2, hi]:
            L = base-d*r
            assert 8*m <= 1000*L <= 9*m
            assert (L-2*k) % d == 0
        blocks += 1
        count += hi-lo+1
    assert 100000*count >= m
    return blocks


def phase_counts(b, ell):
    d = b-1
    u, r = ell, 1
    while gcd(u, b) > 1:
        u //= gcd(u, b)
    support = ell//u
    while pow(b, r, u) != 1 % u or pow(b, r, support):
        r += 1
    q = pow(b, r, ell)
    p = b*q % ell
    assert gcd(p+1-q, ell) == 1
    seen = set()
    for j in range(ell):
        orb = (-j) % support
        gap = (orb*3+5) % 11
        phase0 = -(p+1)*j
        phase = (phase0+(j+gap-3)*q-1) % ell
        assert phase % support == (orb-1) % support
        assert phase not in seen
        seen.add(phase)
        assert (phase0+q-1) % support == (orb-1) % support
        assert (phase0+q) % support == orb
    assert (d*q+1) % ell == (p+1-q) % ell
    return len(seen)


def observations(b, rng):
    d, r = b-1, 5
    p, q, small = b**r, b**(r-1), b**(r-2)
    count = 0
    for _ in range(400):
        c, num = -b//40, rng.randrange(5, b//2)
        for back, lost in [(3, 0), (2, small)]:
            start = (num-back)*q
            end = start+q-lost
            t = rng.randrange(start, end)
            x = rng.randrange(p)
            assert s(t, b) == num-back+s(t-start, b)
            assert (x-t+c+num-1-(x-(t-start)+c+back-1)) % d == 0
            assert s(x, b)+c+num-s(t, b) == s(x, b)+c+back-s(t-start, b)
            count += 1
    return count


def margins():
    count = 0
    for b in [5000, 10000, 65536, 100003]:
        for k0, k1, amin, amax, late in [(76, 86, 52, 54, 73), (30, 31, 52, 72, 28)]:
            for k in [(k0*b+99)//100, k1*b//100]:
                for a in [(amin*b+99)//100, amax*b//100]:
                    for g in [(495*b+999)//1000, 505*b//1000]:
                        q = a-g
                        assert 100*q >= b and 100*(k-q) >= 6*b and 100*(k+q) < 93*b
                        assert 100*(b-k) > 12*b
                        assert 100*(k-late*b//100) > b
                        if k0 == 76:
                            assert 6*(a-late*b//100+(b+99)//100) < -b
                        else:
                            assert 100*(a-late*b//100+1) < 45*b
                            for i in range(5):
                                cost = a+i-(33+2*i)*b//100
                                assert 10*cost >= b and 100*cost <= 41*b
                        count += 1
    return count


if __name__ == "__main__":
    rand = Random(229)
    clocks = [clock_checks(b, rand) for b in [41, 79, 124, 223, 316, 521]]
    print("physical and ordinary clock cases", [sum(row[i] for row in clocks) for i in range(2)])
    print("bands", sum(bands(b, h) for h in [4, 6] for b in [113, 256, 471, 1023, 4711]))
    print("rotations", sum(phase_counts(b, ell) for b in range(20, 96) for ell in range(1, b)))
    print("pre-hold observations", sum(observations(b, rand) for b in range(25, 150)))
    print("endpoint margins", margins())
