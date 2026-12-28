"""Margins and an independent comparison of the two signed digit formulas."""
from fractions import Fraction as F
from pathlib import Path
from random import Random
import sys

from verify_ordered_charge import cycles
from verify_phase_charge import exp_upper


def constants():
    # Section 2. Use L=b(1-exp(-1)) up to the stated one-sided errors.
    b = 128
    assert 1-exp_upper(-F(1)) > F(63, 100)
    assert (1-1/exp_upper(F(1)))*(b+1) < F(64, 100)*b
    assert (2+F(9, b))*F(64, 100) < F(133, 100)
    assert exp_upper(F(1, 3)) < F(14, 10)
    assert 16/exp_upper(F(1))-F(133, 100) > F(101+280, 100)
    assert (F(63, 100)*b-F(133, 100)) > F(101, 100)+F(14, 10)*(1+b//4)
    assert (4*(1-F(3, b))-F(133, 100))*F(63, 100)*b > F(101, 100)+F(14, 10)*(b+1)
    # Section 3. At k=b+4, 16 b^2 k < b^4. Every 20 increments
    # of k increase the argument by a factor below b.
    assert 16*(b+23) < b*b
    assert 5*20 < b+4
    assert 5+3 < F(b+4, 10)
    assert 16 < 20*F(9, 10)
    assert 32*b**3 < b**(b+4) and 10*b**4 < b**(b+4)
    # Section 5. Minimal b, and the two smallest induction exponents.
    assert (b**9+1)*25 < b**10//2
    assert (b**23+1)*26 < b**24//2
    assert (4*b**7*26**2+1)*26 < b**24//2
    assert 27**3 < 26**3*b


def ds(x, b):
    assert x >= 0
    s = 0
    while x:
        x, d = divmod(x, b)
        s += d
    return s


def sample(b, rng):
    B, D = b*b, b-1
    d = rng.randint(1, D-1)
    a = rng.randint(-b//4, b//3-1)
    n = rng.randint(-b+23, 8*b)
    t = rng.randrange(B)
    v = t+1-a+d-D*n
    if v < B:
        z = v + ds(v % B, b) + v//B + a - ds(t, b)
        after = n + (t % b+1-a+d+n)//b + v//B - (2*d >= D)
        assert z == t+2-a+2*d % D-D*after
        q = rng.randint(20, 4*B)
        assert ds(q*B+v, b) >= ds(q, b)+ds(v % B, b)+v//B
    # Last ordinary inputs and monotonicity in a progression.
    P = b**5
    A = a+1
    j = rng.randrange(6*B)
    w = rng.randrange(b**3-D)
    x = P-1-w
    assert P-1-(x+ds(x, b)+A-ds(P-1-j, b)) == w+ds(w, b)-A-ds(j, b)
    assert w+ds(w, b) <= w+D+ds(w+D, b)
    # Large carry on both sides of its clock.
    k = rng.randint(b+4, b+100)
    K = D*k
    Y = rng.randint(1, b-1)*b**k
    v = rng.randrange(16*b*K)
    w = Y-1-v
    i = rng.randrange(20*b)
    assert Y-1-(w+ds(w,b)+A-ds(Y+i,b)) == v+ds(v,b)+1-K-A+ds(i,b)
    j = rng.randrange(K)
    assert Y-1-(w+ds(w,b)+A-ds(Y-1-j,b)) == v+ds(v,b)-A-ds(j,b)


def inventory(path):
    expected = {(b, c[0]): len(c) for b in range(128, 257) for c in cycles(b)}
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        b, y, l, low, high, A, first = map(int, line.split())
        assert expected.pop((b, y)) == l
        assert -b//2 <= first-1 <= low-1 <= b//4
        assert low <= high <= A <= b//3
        assert -b <= 4*(high-1)
        rows.append((low, high, A, first))
    assert not expected and len(rows) == 742
    print("Cycles", len(rows), "lower bounds improved", sum(v[0] > v[3] for v in rows))
    print("C range", min(v[2] for v in rows), max(v[2] for v in rows))
    print("Largest certified difference", max(v[2]-v[0] for v in rows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    constants()
    rng = Random(607)
    for b in (128, 129, 132, 147, 192, 256, 1024):
        for _ in range(120):
            sample(b, rng)
    print("840 paired count, carry, and final step checks passed.")
    if len(sys.argv) == 2:
        inventory(Path(sys.argv[1]))
