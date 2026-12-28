"""Sample identities and rational margins for PhaseCharge and HigherCharge."""
from collections import Counter
from fractions import Fraction as F
from math import exp
from random import Random

from verify_third_passage import digit_sum as s


def exp_upper(x):
    assert -1 <= x <= 1
    term = value = F(1)
    for i in range(1, 13):
        term *= F(x, i)
        value += term
    return value+abs(term)/10


def constants():
    assert exp_upper(F(7, 100)) < 1+F(104, 100)*F(7, 100)
    assert F(98, 99)/(1+F(52, 100)*F(6, 100)) > F(959, 1000)
    assert F(209, 100)/(1-F(209, 10000)) < F(214, 100)
    assert F(431, 1000)*100/7-F(114, 100) > 5
    assert F(132, 1000)+sum(F(i*i, 10**(i-1)) for i in range(4, 16))+F(1, 10**10) < F(16, 100)
    assert F(14, 10)*exp_upper(-1+F(884, 1400)) < F(98, 100)


def cycle_windows(b, tally):
    D = b-1
    R = (D-1).bit_length()
    for d in range(D & -D, D, D & -D):
        x = d
        reached, cost = [], 0
        while x not in reached:
            reached.append(x)
            x = 2*x % D
        for i in range(R):
            x = 2**i*d % D
            cost += min(x, D-x)
        assert cost >= D-1
        l = max(z for z in reached if 2*z < D)
        for v in (2, 3, 7):
            B, delta = b**v, 1+l
            u, w = D-d+delta, D-2*d % D+delta
            assert w == u+s(u, b)-delta
            t = b*b+(d % b)
            x = (t+1)*B-1-u
            a = B-v*D+delta
            assert x+s(x, b)+a-s(t, b) == (t+2)*B-1-w
            assert (x-t+a-1) % D == d
        tally["strings"] += 1


def charges(b, rng, tally):
    D = b-1
    for v in (1, 2, 3):
        B = b**v
        r = exp(-1/B)
        cap = 1.4
        M = 1+0.24/B

        def price(q):
            return r**s(q, b)

        def weight(q):
            if v == 1:
                return min(price(q-i)*exp(max(0, i-2))
                           for i in range(min(18, q)+1))
            beta = 0.5*max(0., min(cap, price(q+1)/price(q))-1)**2
            return min([(1-beta)*price(q)]+[
                cap*price(q-i)*exp(i-1) for i in range(1, min(18, q)+1)])

        def phi(u):
            return (u+0.5*(u != 0))/(r*B)

        for _ in range(50):
            k = rng.randint(1, 7)
            q = rng.randint(2, D)*b**k-rng.randint(1, 4)
            d = rng.randrange(6)
            u, z = [rng.choice([0, 1, B-1, rng.randrange(B)]) for j in range(2)]
            x, y = (q+1)*B-1-u, (q+d+1)*B-1-z
            if y <= x:
                continue
            J = y-x
            middle = sum(weight(q+i) for i in range(d))
            if v == 1:
                gain = middle-weight(q)*(1-min(1., 1.5*u/b))
                gain += weight(q+d)*(1-min(1., 1.5*z/b))
                p = (J-1) % D
                X = min(p, D-p)/D
                charge = (1-0.45*X)*r**(s(x, b)+1-J)
            else:
                gain = M*middle+price(q)*phi(u)-price(q+d)*phi(z)
                charge = r**(s(x, b)+B-v*D-J-(J % D == 1))
            # Short sums use local caps through distance 18, so test only
            # cases where every older row gives a larger candidate.
            assert s(q, b) <= 10*D and s(q+d, b) <= 10*D
            assert gain <= charge+1.e-9, (b, v, q, u, z, gain, charge)
            tally["jump samples"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    rng, tally = Random(290), Counter()
    for b in range(11, 260):
        cycle_windows(b, tally)
        if b < 65 or b % 11 == 0:
            charges(b, rng, tally)
    print(dict(tally))
