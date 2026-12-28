"""Finite comparison certificate for ThirdPassage. Run with assertions enabled.

All computations use integer order bounds. No phase or river label is input.
"""
from collections import Counter


def digit_sum(x, b):
    s = 0
    while x:
        x, d = divmod(x, b)
        s += d
    return s


def row_value(q, u, b):
    return (b+1)*q+2*u-(b-1)*(q//b)


def suffix_min(x, b):
    """Minimum of z+S_2(z) over x <= z < b^2."""
    assert -b*b <= x < b*b
    q, u = divmod(x, b)
    y = row_value(q, u, b)
    return y if q == b-1 else min(y, row_value(q+1, 0, b))


def prefix_max(x, b):
    """Maximum of F(z) over 0 <= z <= x, x < b^3."""
    assert 0 <= x < b**3
    q, u = divmod(x, b)
    y = row_value(q, u, b)
    return y if q == 0 else max(y, row_value(q-1, b-1, b))


def first_block(b, c, start):
    B = b*b
    x = 0
    for t in range(start, B-1):
        x = suffix_min(x, b)+c-t//b-t%b
        assert x >= 0, (b, t, "negative initial path")
        if (t+1) % b == 0:
            assert x >= t+1, (b, t, "missed small multiple")
        if x >= B:
            return t+1
    raise AssertionError((b, "initial ascent"))


def signed_block(b, c):
    B = b*b
    x = 0
    for t in range(B-1):
        if t <= b:
            x = min(x, 0)  # simultaneous restart at any clock through b
        x = suffix_min(x, b)+c-t//b-t%b
        assert x >= -B, (b, t, "signed lower edge")
        if t >= b and x >= B:
            return t+1
    raise AssertionError((b, "signed ascent"))


def invariant_word(b, c, floor, cap, order):
    """A fixed point of a whole descending word, including all fresh starts."""
    x = floor
    for _ in range(8):
        old, peak = x, x
        for t in range(b**order-1, -1, -1):
            x = max(floor, prefix_max(x, b)-c-digit_sum(t, b))
            if x > cap:
                return None
            peak = max(peak, x)
        if x == old:
            return peak
    return None


def bound(b, c, floor, cap, counts):
    assert floor <= cap < b**3
    for order in range(1, 4):
        z = invariant_word(b, c, floor, cap, order)
        if z is not None:
            counts["word order "+str(order)] += 1
            return z
    raise AssertionError((b, c, floor, cap, "missing reverse invariant"))


def check_radix(b, counts):
    B, D = b*b, b-1
    c = (b+2)//3
    I = max(1, b//12-2)
    assert I < c
    counts["largest initial clock"] = max(
        counts["largest initial clock"], first_block(b, c, I))
    counts["largest restart clock"] = max(
        counts["largest restart clock"], signed_block(b, c))

    v = bound(b, c, 4*D, B-2, counts)
    for i in range(b):
        assert v <= B-2, (b, "recovery range")
        v = prefix_max(v, b)-2*D-c+1+i
        if v < 0:
            break
    assert v < 0, (b, "recovery")
    counts["latest recovery"] = max(counts["latest recovery"], i+1)
    bound(b, c-1, 2*D, B//2, counts)
    if b < 64:
        bound(b, c-2, 4*D, 2*B, counts)
        bound(b, c-2, 25*D, 6*B, counts)
    else:
        assert 25*D < B
        bound(b, c-3, 2*D, B, counts)
    assert 2*c+2*(2*c-2).bit_length() <= b+5, (b, "zero lead")
    counts["radices"] += 1


def check_formulas():
    for b in range(11, 65):
        hi = 0
        for x in range(6*b*b+1):
            hi = max(hi, x+digit_sum(x, b))
            assert hi == prefix_max(x, b)
        lo = 2*b*b
        for x in range(b*b-1, -b*b-1, -1):
            lo = min(lo, x+digit_sum(x % (b*b), b)+x//(b*b))
            assert lo == suffix_min(x, b)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_formulas()
    results = Counter()
    for base in range(11, 1024):
        check_radix(base, results)
    print(dict(results))
