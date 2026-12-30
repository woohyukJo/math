"""Endpoint arithmetic for CircularReturns, without listing cycles."""
from fractions import Fraction as F


def short_bound(r):
    k = r//2-1
    return k*r-k*(k+1)//2+11*r


def inequalities():
    assert F(127, 16) > 7 and F(129, 16) > 8
    assert 2**9 > (2*9+1)**2 and 2*19**2 > 21**2
    assert 127*F(1, 4)*(1-F(5, 8)) > 10
    assert 127*F(1, 4)*(1-F(5, 64)) > 16
    assert 127*F(1, 8)*(1-F(9, 32)) > 8
    assert 256 > 9*17
    assert 15*17-128 == 127 and 128-7*19 <= 0
    assert 2**8*2 > 17*(2+16)
    assert 4*(3+2*7) < 127-3
    for w in (1, 2, 3):
        u = w+2*9
        assert w*2**9 > (u+4)*u+3
        assert 2*((u+4)*u+3) > (u+6)*(u+2)+3
    for d, first in ((6, 3), (7, 2), (8, 1)):
        assert first*2**d > 9*(first+2*d)+3
    assert 2**6 > 2*6+2
    assert 2**(8-3) > 2*(8-3)+12
    assert F(3*60, 16) > 2
    assert (6*7+2)*(8*7+2) < 60*7**2
    assert (7-1)*7+sum(range(2, 8)) < F(3, 2)*7**2
    # The large-D argument uses only these endpoint inequalities.
    assert 2**13 < 60*13**2 and 2*7**2 > 8**2
    assert F(3*60, 16) > F(32, 3)
    assert (6*14+2)*(8*14+2)+3 < 60*14**2
    assert 2**7 > 2*15 and 2*14 > 16
    assert 2+1+4+3+1 == 11
    assert [short_bound(r) for r in range(19, 28)] == [
        325, 355, 375, 407, 428, 462, 484, 520, 543]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    inequalities()
    print("Uniform endpoint inequalities for the spacing proof passed.")
