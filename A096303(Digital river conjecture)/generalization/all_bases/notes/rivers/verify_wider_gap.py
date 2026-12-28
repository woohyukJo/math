"""Rational inequalities at the lower endpoint of WiderGap."""
from fractions import Fraction as Q


def exp_bounds(x):
    assert 0 <= x <= 10
    term, lo = Q(1), Q(1)
    for n in range(1, 65):
        term *= x/n
        lo += term
    return lo, lo+term*x/65/(1-x/66)


def check():
    b = 10000
    log_hi = Q(10)
    assert exp_bounds(log_hi)[0] > b
    gap = Q(".68")
    r = exp_bounds(Q(10))[0]
    assert b*(1-1/r)/10 > 999 > exp_bounds(10*gap)[1]
    assert Q(1, 999)+1/exp_bounds(Q(".4"))[0] < (
        1-1/exp_bounds(10*(Q(".12")-Q(1, b)))[0])
    weak = exp_bounds(log_hi*(b+4)/(Q(".95")*b*b))[1]
    assert weak < Q("1.002")
    assert Q("1.002")*(Q(".30")+gap+Q(5, b)) < 1
    assert Q("1.002")*(Q(".25")+gap+Q(8, b)) < 1
    assert gap+Q(".28")+Q(".032")+Q(9, b) < 1
    assert gap+Q(".22")+Q(".032")+Q(8, b) < 1
    for p in (Q("6.55"), Q(5)):
        assert b*(1-1/exp_bounds(p)[0])/p > exp_bounds(p*gap)[1]
    # Divide by b squared. The numerator decreases and the denominator increases.
    outer = Q(".83")*(2+Q(".13")*log_hi)/b
    outer /= (Q(".46")-Q(1, b))*(Q(".11")-Q(3, b))
    assert outer < Q(".01")
    inner = Q(".277")*Q(".18")-Q(".18")**2/2
    assert inner == Q(".03366") and inner-4*Q(".28")/b > Q(".03")
    assert gap+Q(2, b) < Q(".95")
    assert gap+Q(".02")+Q(9, b) < Q(".78")
    assert Q(".959")*(Q(".80")-Q(8, b)) > gap+Q(3, b)
    assert Q(".90")-Q(".20") > gap+Q(5, b)
    assert 1-gap-Q(".20") == Q(".12")
    # All ratios involving log(b)/b above decrease for b >= 10000.
    return outer, inner


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    upper, area = check()
    print("outer upper estimate", upper, "inner integral", area)
