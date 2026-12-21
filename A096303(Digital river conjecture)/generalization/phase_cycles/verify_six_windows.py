"""Integer verification of the local inequality in SixWindows.md."""

from fractions import Fraction


def verify():
    B, M, H = 6**4, 36, 33
    r = Fraction(4, 5)
    L = sum(r**i for i in range(6))
    # One unit of price = 2*scale. A half-step with local additive term
    # k costs r**(3-k)/2. Here -43 <= k <= 36.
    scale = 4**33 * 5**46
    half = {k: 4**(36-k) * 5**(43+k) for k in range(-43, 37)}
    limit = 4 * scale * L**3
    if not (limit.denominator == 1 and half[27] > limit):
        raise ArithmeticError("invalid upper cutoff")
    price = [int(limit)] * (B+1)
    s = [0] * B
    for i in range(1, B):
        s[i] = s[i//6] + i % 6

    def run(x, start, c, cost):
        for u in range(start, M):
            k = c - s[u]
            x += s[x] + k
            if x < 0:
                return
            if x >= B:
                price[B] = min(price[B], cost + half[k])
                return
            cost += 2 * half[k]
        price[x] = min(price[x], cost)

    # Enter through a first partial clock word.
    for u in range(M):
        for v in range(-H, 27):
            c = v + s[u]
            for x in range(H+v+1):
                if (x-u+c-2) * pow(3, u+1, 5) % 5 in (1, 2, 3):
                    run(x, u+1, c, half[v])

    # Paid inputs can be taken strictly increasing. A downward change
    # before an input is free, but a previous hit of B ends the passage.
    for x in range(B):
        cost = min(price[x:B])
        for c in range(-19, 27):
            if (x+c-1) % 5 in (1, 2, 3):
                run(x, 0, c, cost)

    D = Fraction(price[B], 2*scale) / L**3
    if D != Fraction(1941524825620823, 1915512236111250):
        raise ArithmeticError("unexpected cost")
    # Bound the discarded mass and check the expansion factor.
    z = 1/L
    n = 3 + B//5 + 1
    tail = z**n * ((1+Fraction(5*n, B))/(1-z) + Fraction(5, B)*z/(1-z)**2)
    eta = z**4 + tail
    skipped = r**(B-H-3)/(1-r**B)
    D0 = Fraction(101, 100)
    gain = D0*(1-eta)/(1+D0*skipped*L**3)
    if not (D >= D0 and gain > Fraction(251, 250) > 1+r/L**6):
        raise ArithmeticError("insufficient margin")
    if not (r**2*L >= 1 and r**3+r**4+r**5 >= r):
        raise ArithmeticError("digit delay hypotheses failed")
    print("cost / L^3 =", D)
    print("gain > 251/250")


if __name__ == "__main__":
    verify()
