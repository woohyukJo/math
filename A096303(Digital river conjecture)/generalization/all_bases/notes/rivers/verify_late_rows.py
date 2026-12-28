"""Finite digit checks for LateRows. Does not infer asymptotic thresholds."""

from random import Random

from verify_first_excursion import ceildiv, digit_sum, word_length


def run(b, rng):
    D = b-1
    s = lambda n: digit_sum(n, b)
    checks = 0
    for _ in range(1200):
        r = rng.randrange(32, 80)
        Z = rng.randrange(1, 3*b+6)
        k = word_length(Z, b)
        u = r-k-10
        N = r+rng.randrange(6, 12)
        h = b**(N-1)
        a = rng.randrange(Z)
        q = rng.randrange(2, u-9)
        E = b**(u-q-2)
        X = b**(u-6)
        R = b**u
        assert X == E//(b*b)*b**(q-2)
        assert (R-X)//b**q > 3*E
        assert D*(r-u) >= D*k+3*D+5
        V = b**(N-q)
        t0 = rng.randrange(V-5*Z)
        w = rng.randrange(b**q)
        A = ceildiv(rng.randrange(R), E)*E
        assert s(A) <= D*(q+2)
        for start in (0, t0, V-5*Z):
            shift = (h-V+start-a) % Z
            for j in range(5):
                t = start+j*Z
                L = h-V+t-shift
                assert L % Z == a and h-V-Z < L < h
                assert s(L-1) >= D*(q-1)+s(t)-D*(k+1)
                assert D*(r-u+q+2)+s(L-1)-s(A)-s(w)-s(t) >= D*(r-u-k-2)
                checks += 1
        count = ceildiv(h-a, Z)
        signed = 1+(h-V-Z-a)//Z
        assert abs(signed*Z-(h-V)) <= 2*Z
        assert 0 <= a+count*Z-h < Z
        assert h-Z <= a+(count-1)*Z < h
        assert 0 < signed < count

        # The floor may be much larger than the restart cost on the excess.
        p = rng.randrange(2, 11)
        x = b**p
        left = x+rng.randrange(x)
        j = rng.randrange(x//2, left+1)
        if j >= x:
            assert j+s(j)-x <= (j-x)+s(j-x)+1
        else:
            assert j+s(j)-x <= D*p
    return checks


if __name__ == "__main__":
    rng = Random(214)
    print(sum(run(b, rng) for b in range(2, 20)),
          "late prefix and digit comparisons passed")
