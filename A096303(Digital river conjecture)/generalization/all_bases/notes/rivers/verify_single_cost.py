"""Common scalar endpoint inequalities for SingleCost, independent of labels."""
from fractions import Fraction as Q


def explow(x):
    a = result = Q(1)
    for j in range(1, 35):
        a *= x/j
        result += a
    return result


def check():
    R = 36
    B = 2**(R-1)
    assert explow(Q(".70")) > 2
    assert (140*R**2)**2 < B
    assert Q(R+1, R)**4 < 2
    assert Q(1, 24)-Q(1, 100)-Q(1, 100*R)-Q(2*R, B) > Q(1, 32)
    assert (B-1) > 60*R**2
    assert Q(3, 2)*R*R+22*R+1 < 3*R**2
    assert Q(2, 3)+Q(1, 100*R*R)+Q(8, B) < Q(".68")
    assert Q(1, 8)+Q(1, 100*R*R)+Q(2, B) < Q(1, 3)
    assert Q(5, 6)-Q(1, 100*R*R)-Q(10, B) > Q(1, 2)
    assert Q(4, 100*R*R)+Q(3*R*R+7, B) < 1
    upper = Q("22.4")*(Q(".02")+Q(3*R**4+2*R**2, B))
    assert upper < Q(".455")
    # exp(x) <= (1-x/n)^(-n) for x in [0,n).
    limit = (1-Q(".455")/1024)**(-1024)
    assert limit+Q(".001") < 1+1/limit
    assert B**(32*R) > 1000
    print("bound for the exponent", upper, "and integer endpoint checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
