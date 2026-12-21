"""Finite estimates for EightFifth.md."""


def check(ok):
    if not ok:
        raise ArithmeticError("fifth block")


s = [0]*66000
g = [0]*len(s)
for i in range(1, len(s)):
    s[i] = s[i//8]+i%8
    g[i] = max(g[i-1], i+s[i])


def reverse(floor, a, initial):
    x = peak = initial
    for t in reversed(range(4096)):
        x = max(floor, g[x]+a-s[t])
        peak = max(peak, x)
    return peak


def main():
    for high, floor in [(484, 64), (1178, 512)]:
        check(reverse(floor, 1, high) <= high)
    for h in range(28, 512, 7):
        floor = h-4
        x = reverse(floor, -4, floor)
        check(x < 8**(h//7) and reverse(floor, -4, x) <= x)
        for t in (0, 1):
            x = g[x]-h-3+s[t]
            if x < 0:
                break
        check(x < 0)
        if h >= 35:
            v = reverse(h, -2, h)
            check(v < 5*h and reverse(h, -2, v) <= v)
            x = 5*h
            for t in range(9):
                x = g[x]-h-1+s[t]
                if x < 0:
                    break
            check(x < 0)
    # Check both the paper threshold and the smaller Lean induction.
    # Beyond u+s[u], the position alone exceeds the candidate at u.
    for name, start, target, limit in (
        ("paper", 6*4096-5*35, 65536, 10753),
        ("Lean", 6*512-9*7*3, 8192, 963),
    ):
        for phase in (3, 5, 6):
            x, p = start, phase
            for t in range(limit):
                u = x+(p+t-x-2) % 7
                x = min(y+s[y] for y in range(u,u+s[u]+1,7))+3-s[t]
                p = p*2 % 7
                check(x >= 0)
                if x >= target:
                    break
            check(x >= target)
            print(name, "base", phase, t+1, x)
    from fractions import Fraction
    r = Fraction(13,14)
    check(Fraction(88,100)*sum(r**i for i in range(4,8))/r > 1+r)
    print("reverse tests passed")


if __name__ == "__main__":
    main()
