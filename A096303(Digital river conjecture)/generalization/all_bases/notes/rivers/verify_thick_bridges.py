"""Finite checks for RepeatedTranslations and ThickBridges.

Use tractable finite widths, and test the final and outer parts separately.
No lower bound on a cutoff follows from the examples.
"""
from collections import Counter
from math import gcd
from random import Random

from verify_phase_bridge import core, digits, check_schedule, physical_checks


def moebius(n):
    sign = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
        p += 1
    return sign if n == 1 else -sign


def columns(b, rng, tally):
    n = 350
    vals = [0]+[rng.randint(-100, 100) for _ in range(n)]
    vals = [0]+[vals[core(b, j)] for j in range(1, n+1)]
    terms = {j: sum(moebius(v)*vals[j//v] for v in range(1, j+1)
                    if j % v == 0 and gcd(v, b) == 1)
             for j in range(1, n+1) if j % b}
    for j in range(1, n+1):
        z = core(b, j)
        assert vals[j] == sum(c for i, c in terms.items()
                              if z % i == 0 and gcd(z//i, b) == 1)
        tally["inverted columns"] += 1
    assert sum(map(abs, terms.values())) <= sum(
        abs(vals[i])*(n//i) for i in range(1, n+1))


def ceiling_log(b, x):
    e = 0
    while b**e < x:
        e += 1
    return e


def outer(b, p0, tally):
    D = b-1
    n0 = b**p0
    E = D*n0**5
    shifts = {b**i: -E for i in range(p0+1)}
    shifts[n0-1] = -E
    shifts[n0//b+1] = (p0-1)*E
    # A marked large positive and negative payment from the initial list.
    j = n0-2*b-1
    shifts[j] = b**(120*p0+36)-1-D*n0
    shifts[j-1] = 1-b**(120*p0+36)
    marks = set(shifts)
    prev_origin = 2*E
    for p in range(p0+1, p0+3):
        N, M = b**p, b**(p-1)
        t = ceiling_log(b, p+2)
        k = p+40*t+40*p0
        A = p+20*t+20*p0
        B = b**k
        origin = B+E
        shifts[N] = -E
        shifts[M+1] = ((prev_origin+M//4-B)//D)*D
        marks.update((N, M+1))
        for j in range(M+b, N, b):
            shift = shifts[j] = shifts.get(j//b, 0)
            if j//b in marks:
                near = j+1 if shift < 0 else j-1
                assert near not in shifts
                shifts[near] = -shift
                marks.update((j, near))
                assert shifts[max(j, near)] >= 0
                tally["paired occurrences"] += 1
        for j in range(N-1, M+1, -1):
            shifts.setdefault(j, -D*A)
        for j in range(M+1, N+1):
            assert shifts[j] % D == 0
            if j % b == 0:
                assert shifts[j] == shifts.get(j//b, 0)
        for u in (0, N//4, N//2):
            x = origin+u
            for j in range(N, M, -1):
                assert x >= 0
                if 0 <= x-B < B:
                    sx = 1+digits(b, x-B)
                elif x < B:
                    sx = D*k-digits(b, B-1-x)
                else:
                    sx = digits(b, x)
                if j > N-5 or j < M+6 or j % 457 == 0:
                    assert sx == digits(b, x)
                x += sx+shifts[j]+(j > N-3)
                tally["extension steps"] += 1
            # This illustrative width is M/2. The exact finite bound at
            # the least scales can be wider by the last carry.
            assert abs(x-prev_origin-M//4) <= 2*D*k
            if M//4 > 2*D*k:
                assert prev_origin <= x <= prev_origin+M//2
                tally["nested intervals"] += 1
            elif not prev_origin <= x <= prev_origin+M//2:
                tally["outside small interval"] += 1
        prev_origin = origin


def phases_and_charges(b, rng, tally):
    D = b-1
    m = D//(D & -D)
    for _ in range(300):
        A, w, tau = rng.randrange(-20, 30), rng.randrange(650), rng.randrange(1, 300)
        d0 = 10*D+(2-A) % D
        R = 10**5*D+(1-d0) % D-rng.randrange(1000)*D
        zeta = (1-A-tau-w) % m
        r = R+A+w+digits(b, w)+digits(b, tau)
        N, n0 = 800, 40
        for j in range(N, n0, -1):
            u = tau-1-(N-j)
            r = (2*r+(d0+A+digits(b, u-1) if u >= 1 else 0)) % m
        assert (r+pow(2, N-n0+1, m)*zeta) % m == 0
        r0 = pow(2, n0, m)*r % m
        k = rng.randrange(1, m+1)
        eta, K = pow(2, k, m)*r % m, m+2
        assert (-pow(2, k-K, m)*r0+pow(2, n0-K, m)*eta) % m == 0
        tally["initial phases"] += 1

        delay, length = rng.randrange(1, 10), rng.randrange(1, 50)
        ell, mult = rng.randrange(1, 50), rng.randrange(1, 10)
        N1, R2 = rng.randrange(1, 500), rng.randrange(1, 500)
        n1 = N1
        E, z1, z2 = [], [], []
        for j in range(delay+length):
            loss = rng.randrange(n1+1)
            n1 = n1-loss+ell
            z1.append(loss)
            E.append(ell+mult*loss)
            if j >= delay:
                loss = rng.randrange(R2+1)
                R2 = R2-loss+ell+sum(E[-delay-1:])
                z2.append(loss)
        assert sum(z1) <= N1+(delay+length)*ell
        assert sum(z2) <= 500+length*ell+(delay+1)*sum(E)
        tally["loss intervals"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(87)
    counts = Counter()
    for base in (4, 5, 6, 7, 9, 10, 12, 15):
        columns(base, gen, counts)
        phases_and_charges(base, gen, counts)
        if base <= 9:
            physical_checks(base, counts)
            m = (base-1)//((base-1) & -(base-1))
            if m > 1:
                label = [1]
                while 2*label[-1] % m != 1:
                    label.append(2*label[-1] % m)
                check_schedule(base, label, m, -1, counts)
    for base, initial in ((4, 6), (5, 5), (5, 6), (6, 5)):
        outer(base, initial, counts)
    print(dict(counts))
