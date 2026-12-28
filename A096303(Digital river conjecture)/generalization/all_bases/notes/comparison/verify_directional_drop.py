"""Exact bounds for the two directed cases in DirectionalDrop."""
from fractions import Fraction as Q


def certificate():
    c, R, d, C = Q(1, 2), Q(1, 3), Q(1), Q(1)
    values = [C]
    for j in range(1, 7):
        new_R = 1-Q(1, 2**j)
        c = c*R*R/((2+7*c)*new_R)
        R = new_R
        d *= Q(17, 24)/j
        delta = max(d, Q(15, 8)-Q(j+1, 2))
        B = max(2+Q(j+1, 2), 1+(1+Q(j+1, 2))/delta)
        C = min(c/2, C/(1+2*C+Q("3.75")*C/delta+Q("1.45")*B))
        values.append(C)
    return values


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cert = certificate()
    exponents = [0, 7, 11, 17, 26, 38, 53]
    assert all(c >= Q(1, 2**m) for c, m in zip(cert, exponents))
    assert 2/Q("2.71") + Q(".70") < Q("1.45")
    print("velocity drop on the entire line, exponents", exponents)
