"""Finite checks for JointTargets. No tower is expanded."""
from collections import Counter
from random import Random

from verify_local_targets import F, digits
from verify_common_rectangle import physical


def offsets(b, gen, stats):
    D = b-1
    m = D//(D & -D)
    e = (0, 2, D+1, 2*D+3)
    E = max(e)+1
    for _ in range(14):
        d = b**16+gen.randrange(100)
        delta = (1-d) % D
        s0 = d-E
        a = gen.randrange(D)
        t = [delta+E-x for x in e]
        v = [(b**(E-x)-1)//D for x in e]
        V = max(v)+5
        B = b**90
        assert all(digits(v[i], b)+e[i]+s0 == d for i in range(len(e)))
        assert len(set(t)) == len(t)
        K = m+2
        targets = [gen.randint(1, m) for _ in e]
        z = [10**5*D+(s0-a) % D-1]*len(e)
        # A first zero step resolves an exact tie across all drifts.
        z = [F(y, b)+t[i] for i, y in enumerate(z)]
        assert len(set(z)) == len(t)
        # Use separate bounded starting values for the post-separation
        # test, preserving the congruence at the given step.
        for i in range(len(z)):
            z[i] += i*10**7*D
        it = 1
        left = set(range(len(e)))
        while left:
            test = [F(y, b)+t[i] for i, y in enumerate(z)]
            a0 = min(test)
            ii = test.index(a0)
            assert ii in left and test.count(a0) == 1
            gamma = a0 % D+1
            lam = ((V-v[ii])*B+(K-targets[ii])*d)//D
            next_z = []
            for i, x in enumerate(test):
                if x == a0:
                    y = D*lam+2*gamma-2+D*(a0//D)+t[i]
                else:
                    u = x-a0-1
                    assert u.bit_length() < lam
                    y = F(u, b)+2*gamma+D*(a0//D)+t[i]
                assert (y+t[i]-4*(z[i]+t[i])) % D == 0
                if i not in left or i == ii:
                    high, low = divmod(y, B)
                    assert high == V-v[i]
                    assert abs(low-(K-targets[i])*d) < d//10
                    stats["low part preserved"] += 1
                next_z.append(y)
            z = next_z
            it += 2
            left.remove(ii)

        E0 = D*((V*B+K*d)//D)
        for a0 in (3, 0, -1, 0, -1, -1, 0, -1):
            for i, w in enumerate(z):
                new = F(w, b)+t[i]+a0*E0
                assert (new+t[i]-2*(w+t[i])) % D == 0
                z[i] = new
            it += 1
        for i, x in enumerate(z):
            y = -1-x
            high, low = divmod(y, B)
            assert high == v[i] and abs(low-targets[i]*d) < d//10
            assert (low+d-pow(2, it, D)*(a+e[i])) % D == 0
            stats["terminal address and phase"] += 1


def complements(gen, stats):
    for b in (4, 5, 6, 8, 12):
        D = b-1
        for _ in range(320):
            e = gen.randint(0, 8)
            s0 = gen.randrange(1, 40)
            d = s0+e+gen.randrange(4, 50)
            dt = d+(1-d) % D
            f = gen.randint(2, 4)
            Z = D*gen.randint(1, 4)
            W = b**f*Z
            v = D*gen.randrange(4)
            L = (W+v-dt+1)//D
            if L < 14:
                continue
            j = gen.randrange(1, 13)
            r = gen.randrange(b**f)
            w = s0-1+D*L-digits(j*W+r, b)
            assert j*W+r-w-e == (j-1)*W+F(r, b)+digits(j*Z, b)-v+dt-e-s0
            stats["common inner carry"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    counter = Counter()
    rng = Random(191)
    for base in (4, 6, 7, 10, 11, 17):
        offsets(base, rng, counter)
    complements(rng, counter)
    for base, exponent in ((4, 4), (6, 3), (7, 3), (8, 3)):
        physical(base, exponent, 3, counter)
    print(dict(counter))
