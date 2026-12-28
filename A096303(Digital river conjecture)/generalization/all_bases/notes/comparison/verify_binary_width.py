"""Rational endpoint checks for BinaryWidth and FastFloor.

The inequalities are uniform. There is no list of radices or cycles.
"""
from fractions import Fraction as F


def check():
    # Four- and three-step charges in BinaryWidth, Section 2.
    for k, after, threshold in ((4, 2, F(1, 12)), (3, 2, F(1, 6)), (3, 1, F(1, 5))):
        assert (2**(k+after)-1)*threshold >= 2**after+1
    for k in range(5, 9):
        assert F(1, 2*k)+F(1, 2*k*(k+1))-F(1, 2**(k-1)-1) > F(1, 24)
    assert 2**8-1 > 2*9*10
    assert F(1, 5)-F(1, 15) > F(1, 12)
    assert F(1, 6)-F(1, 31) > F(1, 12)
    assert 2**6-1 > 7*8
    assert 2**11-1 > 12*23
    assert 2**5 > 5*6
    assert F(1, 4)-F(1, 8) >= F(1, 12)
    # Truncate from below and above to bound the two logarithms.
    x = F(8, 25)
    assert 1+x+x*x/2+x**3/6+x**4/24 > F(11, 8)
    # log(16/11) = 2 atanh(5/27) > 10/27
    assert F(10, 27) > F(4, 11)
    assert F(3, 4)-F(11, 8)*x-F(3, 8*12) > F(1, 4)
    assert 4*(2+1+F(3, 8)) < 14
    assert F(1, 12)-F(1, 2048)-F(13, 312) > 0
    e = F(10, 313)+F(44, 313**2)
    assert 313*e/(1-e) < F(106, 10)
    assert 13*F(313, 312) < F(1305, 100)
    assert 2+F(1305, 100)+F(106, 10) < 26


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
    print("Binary gap and exponential potential margins passed.")
