"""Six decimal exits and two changes of digit sum in DecimalTerminal.md."""

# phase, first passage (t,w), first and second negative entries, remaining
# steps, final correction
ROWS = [
    (1, 672, 0, 636, -2, 589, -6, 588, -33),
    (8, 742, 3, 684, -3, 664, -12, 663, -30),
    (5, 744, 10, 690, -12, 672, -4, 671, -22),
    (4, 746, 16, 691, -17, 675, -1, 674, -19),
    (2, 747, 3, 692, -1, 674, -11, 673, -29),
    (7, 762, 6, 729, -15, 689, -23, 688, -50),
]


def s(x):
    if x < 0:
        raise ValueError(x)
    return sum(map(int, str(x)))


def check(test):
    if not test:
        raise ArithmeticError("decimal terminal calculation")


def word():
    U = 10**4
    count = 0
    for q in range(45):
        p = (q+1) % 9
        if p % 3 == 0:
            continue
        x = q
        for i in range(U):
            x += s(x)+2-s(i)
            if x < 0 or x >= U:
                break
        check((p, U-i-1, x-U) in [row[:3] for row in ROWS])
        count += 1
    print("unit starts checked", count)


def transitions():
    # A direct check of both changes with l2 = 4, l1 = 1130.
    # Stop immediately after the second change.
    X, Y = 10**1130, 10**4
    for p, t, w, t1, z1, t2, z2, u, delta in ROWS:
        check((t+w+1-p*pow(2, (4-t) % 6, 9)) % 9 == 0)
        z = -3-w-s(w)-s(t)
        m = t-1
        y = X+242+z
        for prefix, b, shift, time, target in [
                (1, 242, X, t1, z1), (2, 170, X+Y, t2, z2)]:
            z += b
            while z >= 0:
                check(m > 0 and y-shift == z)
                z += s(z)+prefix-2-s(m-1)
                y += s(y)-2-s(m-1)
                m -= 1
            check((m, z) == (time, target) and y-shift == z)
            z += prefix-3-s(-1-z)-s(m-1)
            y += s(y)-2-s(m-1)
            m -= 1
        check((m, z) == (u, delta))
        check(y == X+Y+36+delta)
        check(pow(2, u, 9) == p)
        print("phase", p, "remaining", u, "extra", 688-u)


if __name__ == "__main__":
    word()
    transitions()
