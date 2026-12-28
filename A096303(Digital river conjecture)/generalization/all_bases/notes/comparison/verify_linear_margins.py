"""Exact rational checks for the scalar inequalities in LinearMargins."""
from fractions import Fraction as Q


def radius(j):
    return Q(1, 3) if j == 0 else 1-Q(1, 2**j)


def check_recursion():
    c = Q(1, 2)
    product = Q(1)
    for j in range(128):
        R = radius(j)
        assert c * R >= Q(1, 512 * 2**j)
        k = c/(2*(1+c))
        if j >= 1:
            assert 2**j * c > Q(1, 256)
            product *= R
            assert product > Q(1, 4)
        if j == 1:
            assert Q(1, 50) < c == Q(2, 99) < Q(1, 49)
        nxt = c*R**2/((2+7*c)*radius(j+1))
        assert nxt == k*R**2/((1+5*k)*radius(j+1))
        assert 0 < nxt <= c/2
        c = nxt
    assert Q(1, 50)*Q(1, 4)*Q(6, 7) > Q(1, 256)


def check_step():
    tests = 0
    for R in (Q(1, 3), Q(1, 2), Q(3, 4), Q(15, 16), Q(1)):
        for c in (Q(1, 2), Q(2, 99), Q(1, 1024)):
            k = c/(2*(1+c))
            for n in range(1, 101):
                r = R*Q(n, 100)
                assert 1-1/(1+c*r*r/2) >= k*r*r
                assert 1-1/(1+c*r) >= 2*k*r
                assert 1/r-1/(r+k*r*r) >= k/(1+k)
                bound = 4+(1+k)/k*(1/r-1/R)+(1+r-R)/(k*R*R)
                assert bound <= 4+(1+k)/(k*R*r) <= (1+5*k)/(k*R*r)
                tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_recursion()
    print("128 coefficient recursions and", check_step(), "period estimates")
