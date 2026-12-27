"""Integer identities for PowerRows. No limiting margin is assumed."""
from collections import Counter
from random import Random

from verify_successive_rows import s


def shifted(b, rng, out):
    D, P = b-1, b**6
    Q, R, W, T = P//b, P//b**2, P//b**2, P//b**3
    for _ in range(2500):
        a = rng.randrange((b+1)//2, b)
        t0 = rng.randrange(R, Q)
        q, w0 = t0//R, (t0//T) % b
        w = w0 if 2*w0 >= 3*(2*a-b) else 0
        J = b*q+w
        assert 0 <= t0-J*T < T*(1+3*(2*a-b)/2)
        j = rng.randrange(J, b*b)
        cost = s(j-J, b)-s(j, b)
        assert cost == -q-w+D*(j % b < w)
        assert a+cost <= a if w == 0 else a+cost <= a+D-w
        assert -2*b <= a+cost <= 2*b
        out["borrow" if j % b < w else "no borrow"] += 1
        z = rng.randrange(4*W)
        t = rng.randrange(T)
        y, i = (j-J)*W+z, j*T+t
        assert s(y, b)+a-s(i, b) <= s(z, b)+a+cost-s(t, b)
        assert (y-i+a-(z-t+a+cost)) % D == 0
        assert (b*b-J+1)*W < P
        out["shifted cells"] += 1


def physical(b, rng, out):
    D = b-1
    h = 6
    P, Q = b**h, b**(h-1)
    A = (3*b)//4
    d = P-D*h-A
    for _ in range(1500):
        n = rng.randrange(1, b-4)
        p = rng.randrange(n)
        t = rng.choice([Q-1, rng.randrange(Q)])
        v = rng.choice([-1-rng.randrange(P), rng.randrange(P), P-1])
        x = (p*Q+t+1)*P-1-v
        a = A-p
        if v >= 0:
            y = v+s(v, b)+a-s(t, b)
        else:
            y = v+D*h+a-s(t+1, b)-s(-1-v, b)
        hold = int(y >= P)
        y -= hold*P
        i = p*Q+t+1-hold
        xx = (i+1)*P-1-y
        assert xx == x+s(x, b)+d
        assert (v-t+a-1+x+d) % D == 0
        assert (y-i+A-1-2*(v-t+a-1)) % D == 0
        out["hold" if hold else "advance"] += 1
        z = rng.randrange(4*Q*P)
        assert s(n*Q*P+z, b) == n+s(z, b)
        assert (n*Q*P+z+d-z-(d+n)) % D == 0
        row = rng.randrange(Q)
        to_last = (n*Q-(row-1))+n
        assert to_last+3*(Q+1)-1 == (n+3)*(Q+1)-row
        out["final translation"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    gen = Random(103)
    stats = Counter()
    for base in (6, 9, 13, 24, 47, 178, 10**4+1, 10**12):
        shifted(base, gen, stats)
        physical(base, gen, stats)
    print(dict(stats))
