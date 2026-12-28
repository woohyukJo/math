"""Common widths, binary-run endpoints and Fourier constants for RelativeWidth."""
from fractions import Fraction as Q
from verify_eight_rotations import S, certify


def exp_upper(x):
    return (1-x/4096)**(-4096)


def check():
    w = certify()
    assert 2048*w[5] < w[0] and w[5] < S >> 13
    assert Q(1, 6)-Q(1, 8) == Q(1, 24)
    assert Q(31, 20)-1 > Q(1, 2)
    assert Q(1, 4)-Q(1, 15) > Q(1, 6)
    assert 2**(6-1)-1 > 4*6
    assert -Q(3, 4)+Q(11, 8)*(Q(1, 2)+Q(".32")) <= Q(1, 2)-Q(1, 10)
    assert (1+128*Q(".694"))**2 < 2**13
    assert Q(1, 2**23)+Q(6, 2**18) < Q(1, 2**15)
    assert Q(1, 2**15)+Q(2, 2**18) < Q(1, 2**14)
    assert Q(2**38, 2**128)+Q(2**(7+7+2+38), 2**64) < Q(1, 512)
    err = Q(1, 512)
    assert Q(1, 2)-err-Q(".06") > Q(".43")
    assert (Q("1.57")+err)/(Q(".57")+err) > exp_upper(Q(1))
    assert (Q("1.57")+err)/(1+err) > exp_upper(Q(".44"))
    print("sixth absolute and relative width checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
