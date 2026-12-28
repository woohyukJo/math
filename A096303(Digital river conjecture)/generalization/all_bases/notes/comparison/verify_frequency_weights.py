"""Endpoint arithmetic in FrequencyWeights."""
from fractions import Fraction as Q
from math import isqrt


def check():
    product = Q(1)
    for p in range(3, 256, 2):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        root = isqrt(p << 32)
        product *= max(Q(1), Q(root+2**16, root)**40/p)
    assert product < 10**40
    assert Q(1, 16) < Q(8*69, 100*40)
    b = 2**96
    c = 2+96*Q(".694")
    assert (Q(20, 9)*c*c*2**32)**40 < b**19
    assert (Q(10, 3)*c/(Q(".08")/2**34-Q(1, b)))**40 < b**19
    assert Q(1, 2**15)+Q(6, 2**16) == Q(1, 2**13)
    assert Q(1, 2**13)+Q(2, 2**16) < Q(1, 2**12)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
    print("divisor weights, two Fourier estimates and fast comparison passed")
