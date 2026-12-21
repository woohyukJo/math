"""Rational mass and prefix checks for DecimalWindow.md."""

from fractions import Fraction as F

r = F(7, 8)
L = sum(r**i for i in range(10))


def s(x):
    return sum(map(int, str(x)))


def check(test):
    if not test:
        raise ArithmeticError("grid verification")


def mass(x):
    if x != int(x):
        return mass(10*x)/L
    return sum(r**s(i) for i in range(int(x)))


def edge(a, i, v, j, w, z):
    k = F(128 if a == 3 else 113, 100)
    check(mass(w if z is None else z)-mass(v) < k*(mass(j)-mass(i)))
    if z is not None:
        budget = s(j)+a-2
        m = w-1
        while s(m) > budget:
            m -= 1
        # In this table the remaining budget fits in one digit.
        check(0 <= budget-s(m) < 10 and m+F(budget-s(m), 10) == z)


def unit(i, v, j, w):
    check(s(v) == s(i)+1 and w-v <= 10*(j-i))
    check(all(s(i+u) == s(i)+s(u) for u in range(j-i)))
    check(all(s(v+u) == s(v)+s(u) for u in range(w-v)))


def main():
    edge(3, 0, 0, 1, 2, F(11, 10))
    edge(3, 1, 2, 2, 10, 3)
    edge(3, 2, 10, 5, 14, F(132, 10))
    edge(3, 5, 14, 10, 100, 20)
    edge(4, 9, 0, 13, 4, F(33, 10))
    edge(4, 13, 4, 15, 7, F(62, 10))
    unit(15, 7, 16, 10)
    edge(4, 16, 10, 20, 12, F(112, 10))
    unit(20, 12, 21, 20)
    edge(4, 21, 20, 30, 30, 23)
    edge(4, 30, 30, 32, 33, F(322, 10))
    unit(32, 33, 33, 40)
    edge(4, 33, 40, 40, 50, 42)
    unit(40, 50, 42, 70)
    edge(4, 42, 70, 100, 200, 120)
    unit(10, 20, 18, 100)
    edge(4, 18, 100, 20, 101, F(1003, 10))
    edge(4, 20, 101, 22, 104, F(1032, 10))
    unit(22, 104, 23, 110)
    edge(4, 23, 110, 30, 120, 113)
    edge(4, 30, 120, 32, 123, F(1222, 10))
    unit(32, 123, 33, 130)
    edge(4, 33, 130, 40, 140, 132)
    unit(40, 140, 46, 200)
    edge(4, 46, 200, 47, F(20001, 100), None)
    print("all decimal grid inequalities passed")


if __name__ == "__main__":
    main()
