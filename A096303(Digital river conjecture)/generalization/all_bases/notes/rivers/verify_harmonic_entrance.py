"""Rational lower bounds for the width permitted by HarmonicEntrance."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_crossing_potential import partial, log_bounds

ROWS = ((160, 7, 695), (256, 9, 741), (400, 12, 774), (512, 14, 790),
        (1000, 22, 824), (2000, 36, 850), (5000, 71, 874),
        (10**4, 123, 888), (10**5, 833, 919),
        (10**6, 6275, 937), (2000000, 11666, 941),
        (4000000, 21782, 944))


def harmonic_upper(j):
    scale = 10**14
    return Q(sum((scale+i-1)//i for i in range(1, j+1)), scale)


def width(q, j):
    assert q >= 160 and 5 <= j <= q//20
    v = 1+log_bounds(Q(j))[0]+Q(49, 50*q)
    v -= Q(j, q)*(Q("5.92")+log_bounds(Q(q, j))[1])
    assert v > 0
    return v/(1+harmonic_upper(j))-Q(5, 2*q)


def constants():
    h = Q(137, 60)
    assert harmonic_upper(5)-h <= Q(5, 10**14)
    assert 2*5/(1+h) > 3
    assert Q("1.92")*Q("1.1")/(1+h)+Q(6, 160) < Q(".7")
    assert log_bounds(Q(10))[0]-h > Q(".01")
    assert log_bounds(Q(160))[0] > 5
    assert partial(Q(9)) > 8000
    assert Q(1, partial(Q("1.10")))+Q(1, partial(Q(".41"))) < Q(".997")
    assert Q(1, 8000-1) < Q(".003")/2
    assert log_bounds(Q(79))[0] > 2
    assert Q(1, 9) < Q(".139")
    assert Q(1, 9)*(1+Q(".70")+Q(2, 160)) < 1


def example():
    # Formal coefficient data only.
    b, q, j = 10**4, 512, 14
    lam = Q(15, b)
    gap = 4500
    U = 520
    assert lam*q <= 1 and lam*b > log_bounds(Q(q))[1]+4
    assert 1+1/lam < partial(gap*lam)
    assert lam*U < width(q, j)
    assert partial(lam*U) > 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    for q, j, numerator in ROWS:
        z = width(q, j)
        assert z > Q(numerator, 1000)
        print(q, j, z*10**6//1)
    example()
