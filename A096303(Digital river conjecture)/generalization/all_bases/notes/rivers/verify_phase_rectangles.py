"""Finite identities in PhaseRectangles and ExceptionalOrders."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, prod
from random import Random


def split(b, ell):
    u = ell
    while gcd(b, u) > 1:
        u //= gcd(b, u)
    return ell // u, u


def grids(rng, stats):
    for _ in range(2300):
        b = rng.randrange(9, 340)
        D = b-1
        ell = rng.randrange(1, b)
        g, u = split(b, ell)
        Q = b**rng.randrange(10, 18)
        P = b*Q
        assert gcd(Q, ell) == g
        phase = rng.randrange(ell)
        j0 = b*9
        aux = rng.randrange(b)
        step = g*(D+pow(Q, -1, u))
        n = rng.randint(1, 7)
        w = rng.randint(1, 7)
        first = (phase+(j0+aux)*Q) % ell
        union = set()
        pred = set()
        for t in range(n):
            j = j0-g*t
            pj = phase+(P+1)*g*t
            for a in range(w):
                actual = (pj+(j+aux+a)*Q) % ell
                adjusted = (first+Q*((step*t+a) % u)) % ell
                assert actual == adjusted
                union.add(actual)
                pred.add((t*step+a) % u)
        assert len(union) == len(pred)
        stats["orbit coordinates"] += 1


def shifts(rng, stats):
    def s(x, b):
        ans = 0
        while x:
            x, a = divmod(x, b)
            ans += a
        return ans

    for _ in range(16000):
        b = rng.randrange(15, 500)
        Q = b**rng.randint(2, 10)
        c = rng.randint(-b//4, b//4)
        v = rng.randint(1, b//6+1)
        j = rng.randint(3, b//4)
        a = rng.randint(0, b//10)
        q = j+v
        i = rng.randrange((b-q-a)*Q)
        z = rng.randrange((b-a)*Q)
        X, T = a*Q+z, (q+a)*Q+i
        assert s(X, b)-s(T, b)+c+v+j == s(z, b)-s(i, b)+c
        assert (X-T+c+v+j-(z-i+c)) % (b-1) == 0
        stats["matched prefixes"] += 1


def resonance(stats):
    # On a missed rectangle a short multiple must have tiny residue.
    for n in range(3, 100):
        for s in range(n):
            for w in {2, 1+n//6, 1+n//2}:
                bound = (2*n+w-1)//w
                N = 3*bound+2
                q = min(range(1, bound+1), key=lambda t:
                        min(t*s % n, -t*s % n))
                e = min(q*s % n, -q*s % n)
                assert 2*e <= w
                seen = {(i*s+j) % n for i in range(N) for j in range(w)}
                assert len(seen) >= min(n, w+((N-1)//q)*e)
                if len(seen) != n:
                    assert e*N <= 2*q*n
                    stats["short residue"] += 1
                else:
                    stats["full cover"] += 1
    # A rational representative uses the written (possibly nonunit)
    # denominator. Check the multiplication and the two possible signs.
    for g in (1, 3, 5):
        for sign in (-1, 1):
            for k in range(8, 50):
                u = 2*(g*10000*k+1)
                b = k*(u//2)+sign
                if gcd(b, u) != 1:
                    continue
                group = []
                z = 1
                while z not in group:
                    group.append(z)
                    z = b*z % u
                q = 2
                reps = {}
                for z in group:
                    v = q*g*(b-1+z)
                    e = (v+u//2) % u-u//2
                    reps[z] = e
                values = {z: 1+Fraction(e-reps[1], g*q)
                          for z, e in reps.items()}
                for x in group:
                    for y in group:
                        assert values[x]*values[y] == values[x*y % u]
                assert Fraction(reps[1], g*q) == values[b % u] == sign
                assert (b-sign) % (u//gcd(u, q)) == 0
                stats["nonunit denominator"] += 1


def factors(x):
    out = {}
    i = 2
    while i*i <= x:
        if not x % i:
            a = 0
            while not x % i:
                a += 1
                x //= i
            out[i] = a
        i += 1
    if x > 1:
        out[x] = 1
    return out


def arithmetic(stats):
    for b in range(4, 16000):
        D = b-1
        primes = factors(D)
        phi = prod((p-1)*p**(e-1) for p, e in primes.items())
        odd = [p for p in primes if p > 2]
        if not odd:
            continue
        exponent = lcm(*((p-1)*p**(primes[p]-1) for p in odd))
        g, u = split(b, exponent)
        assert phi % exponent == 0
        assert phi >= exponent*2**(len(odd)-1)
        p = max(odd)
        U = gcd(u, D)
        assert (D//U) % p == 0
        U = gcd(u, D+2)
        v, w = (D+2)//U, phi//U
        P, num = 1, 1
        for prime in primes:
            assert num*v > P*w
            assert prime <= (len(primes)+2)*P*v
            P *= prime
            num *= prime-1
        assert D//P <= 2*w
        B = prod(l-1 for l in odd)
        assert B % g == 0
        a = (p-1)//gcd(g, p-1)
        r = (p-1)//a
        M = D//p
        assert (B//g) % a == 0
        assert (M+1) % prod(factors(r)) == 0
        stats["prime factorizations"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(194)
    totals = Counter()
    grids(gen, totals)
    shifts(gen, totals)
    resonance(totals)
    arithmetic(totals)
    print(dict(totals))
