"""Clock, phase and integer-slack checks for BothSpeeds."""
from collections import Counter
from random import Random
from verify_single_drift import digits
from verify_zero_lead_rows import orbit_count


def test(b, rng, stats):
    D, C = b-1, (b+2)//3
    for _ in range(25):
        h = rng.randrange(8, 14)
        P, Q, R = b**h, b**(h-1), b**(h-2)
        c = rng.randrange(1-(3*b+7)//8, C+1)
        g = c+rng.randint(3, (17*b)//25)
        J = g-c-2
        K = (7*b-10*J-40+9)//10
        assert K >= 1
        j = rng.randrange(3, b-6)
        v = rng.randrange(1, b-j-1)
        A = c+v
        q = j+v
        d = b-q+1
        t = (q-1)*Q+rng.randrange(R+h**3)
        assert j*Q <= t < q*Q
        u = rng.randrange(Q-R)
        assert A+j-digits(b, (q-1)*Q+R+u) == c-digits(b, u)
        s = rng.randrange(d*Q-1)
        assert A+j-digits(b, (q-1)*Q+s) == c+1-digits(b, s)
        assert A+j-digits(b, (q-1)*Q+s+1) == c+1-digits(b, s+1)
        assert A+j-digits(b, P) == c+1-digits(b, d*Q)+D
        assert b-v-j-1 == d-2
        ell = rng.randint(1, b-2)
        G = orbit_count(b, ell)
        phase = rng.randrange(ell)
        cut = (phase+q*Q) % ell
        for k in (0, K-1, rng.randrange(K)):
            T = (q-2)*Q+k*R
            Z = (J+k)*Q
            assert (q-1)*Q-T == (b-k)*R
            assert (b-J-k-2)*10 > 20+3*b
            assert 0 < J and b-k >= 3
            x = rng.randrange(P-Z)
            u = rng.randrange((b-k)*R)
            assert A+j+digits(b, Z+x)-digits(b, T+u) == g+digits(b, x)-digits(b, u)
            assert (x+g-1-(Z+x-T+A+j-1)) % D == 0
            p0 = (T-1+phase) % ell
            assert p0 == (cut+k*R-2*Q-1) % ell
            if R % G == 0:
                assert (p0+1-cut) % G == 0
                stats["previous orbit"] += 1
            stats["matched cells"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    stats, rng = Counter(), Random(352)
    for b in range(128, 700):
        test(b, rng, stats)
    print(dict(stats))
