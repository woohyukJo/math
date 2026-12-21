"""Check EightTerminal.md using integer digit arithmetic only.

The word calculation stops at its first exit. The residual calculation
is independent of the exponent. --direct also uses ordinary octal strings
for one large representative per construction.
"""

from sys import argv


def s(x):
    if x < 0:
        raise ValueError(x)
    digits = oct(x)[2:]
    return sum(i * digits.count(str(i)) for i in range(1, 8))


# a, high speed, low speed, switch, next drift slope, high prefix
# correction, trailing zero correction, remainder, drift correction
PARAMS = [(1, 7, 2, 47, 1, -1, 3, 148, -6),
          (2, 5, 3, 409, 2, 10, 4, 284, -7)]

# residue, time remaining, overshoot, extra steps, terminal coordinates
ROWS = [
    [(4, 39, 5, 8, -56, 551), (2, 44, 7, 3, -21, 580),
     (1, 47, 3, 1, 0, 619)],
    [(5, 378, 5, 26, -155, 9413), (3, 405, 12, 7, -20, 10065),
     (6, 416, 2, 0, 21, 10298)],
]


def check_word():
    size = 8**5
    digits = [0]*size
    for i in range(1, size):
        digits[i] = digits[i//8] + i % 8
    for a, rows in enumerate(ROWS, 1):
        for p, t, w, *_ in rows:
            count = 0
            for z in range((p-a+1) % 7, 250, 7):
                x = z
                for i in range(size):
                    x += digits[x] + a - digits[i]
                    if x < 0 or x >= size:
                        break
                if (size-i-1, x-size) != (t, w):
                    raise ArithmeticError((a, p, z, i, x))
                count += 1
            print("coefficient", a, "residue", p, "count", count)


def check_tail(params, rows, direct=False):
    a, A, L, j, d, S, v, b, d0 = params
    if (b+S) % 7 or (d0+a-2) % 7:
        raise ArithmeticError("prefix residue")
    if direct:
        l = 5
        W = 7*8**l
        n = l + (A-L)*(W//7) + v
        m, rem = divmod(L*W+S, 7)
        C = (rem+1)*8**m - 1
        X = C*8**n
        H = X-A*(j-1)*W+b
        if H % 7 or s(C) != L*W+S or not C % 8:
            raise ArithmeticError("prefix")
    for p, t, w, k, before_x, before_z in rows:
        x, z = -A*(j-1), b-a-1-w-s(w)-s(t)
        for u in range(t-1, -k-1, -1):
            if not 0 <= z < 8**5:
                raise ArithmeticError((p, u, z))
            if u == 0 and (x, z) != (before_x, before_z):
                raise ArithmeticError((p, x, z))
            if u == -k:
                break
            add, slope = (-a-s(u-1), 0) if u > 0 else (d0, d)
            if x < 0:
                z += s(z)+S-1+7*v-s(-7*x-1)+add
                x += A+slope
            else:
                z += s(z)+S+s(7*x)+add
                x += L+slope
        if (x, z) != [(3, 622), (21, 10298)][a-1]:
            raise ArithmeticError((p, x, z))
        if direct:
            y = H-a-1-w-s(w)-s(t)
            for u in range(t-1, 0, -1):
                y += s(y)-a-s(u-1)
            if y-X != before_x*W+before_z:
                raise ArithmeticError("direct arrival")
            for _ in range(k):
                y += s(y)+d*W+d0
            if y-X != x*W+z:
                raise ArithmeticError("direct meeting")
        print("coefficient", a, "residue", p, "meeting", x, z)


if __name__ == "__main__":
    check_word()
    for params, rows in zip(PARAMS, ROWS):
        check_tail(params, rows, "--direct" in argv)
