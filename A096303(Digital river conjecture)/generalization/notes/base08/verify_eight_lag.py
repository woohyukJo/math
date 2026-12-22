"""Exact finite estimates for EightLag.md. Standard Python, no external packages."""
from fractions import Fraction as F

PHASES = (3, 5, 6)


def check(test):
    if not test:
        raise ArithmeticError("lag check failed")


def digit_table(n):
    d = bytearray(n)
    for i in range(1, n):
        d[i] = d[i >> 3] + (i & 7)
    return d


def lag_base(s):
    best = 0
    for i in range(513):
        for x in range(141):
            if (x-i+3) % 7 not in PHASES:
                continue
            for j in range(i, 513):
                c = max(64, 64*((j+61)//64))
                if x < 0 or x >= 8*c:
                    break
                if j == 512:
                    best = max(best, x)
                x += s[x]+4-s[j]
    print("maximal lagging endpoint", best)
    check(best == 2745)


def peak(c, p, length, floor, limit, s):
    x = high = floor
    for i in range(length):
        y = max(x, floor)
        y -= (y-i+c-1-p) % 7
        m = y+s[y]
        z = y-7
        while z >= 0 and z+limit > m:
            m = max(m, z+s[z])
            z -= 7
        x = m+c-s[i]
        high = max(high, x)
        if high >= len(s):
            raise ArithmeticError("input range")
        p = 2*p % 7
    return x, high


def small_clocks(s):
    for p in PHASES:
        x, m = peak(1, p, 4096, 140, 35, s)
        check(x <= 133 and m <= 1200)
    for k in range(3, 7):
        a = 8**k
        out = []
        for p in PHASES:
            x, m = peak(3, p, 7*a, 7*a, 7*(k+2), s)
            check(m < 48*a)
            out.append(m)
        print("short block", k, out)


def grid(s):
    r = F(5, 6)
    L = sum(r**i for i in range(8))
    D = F(1313657522829151121, 1168175840861577966)
    z = 1/L
    bad = z**2 + z**3 + z**588*((1+F(7*588, 4096))/(1-z) +
                                  F(7, 4096)*z/(1-z)**2)
    missed = r**(4096-40-3)/(1-r**4096)
    gain = D*(1-bad)/(1+D*missed*L**3)
    check(gain > F(21, 20))
    print("gain", float(gain))

    w = [F(0)]
    for i in range(3584):
        w.append(w[-1]+r**s[i])
    cuts = [(64, 10, 16), (65, 25, 64), (72, 106, 128),
            (77, 170, 176), (80, 194, 200), (81, 209, 256),
            (96, 394, 512), (144, 772, 1024), (192, 1246, 1536),
            (217, 1745, 1792), (320, 2625, 3072), (328, 3146, 3584)]
    i, t = 56, 0
    for j, u, v in cuts:
        check(i < j and t < u < v)
        check(w[u]-w[t] < F(21, 20)*L*(w[j]-w[i]))
        check(all(s[a] >= s[j]+2 for a in range(u, v)))
        i, t = j, v
    check(t == 3584 and i == 328)
    print("twelve grid comparisons passed")


if __name__ == "__main__":
    digits = digit_table(8**8)
    lag_base(digits)
    grid(digits)
    small_clocks(digits)
