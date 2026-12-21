"""Finite tests for EightFourth.md."""

from fractions import Fraction as F

B, M, H, G = 4096, 64, 40, 25
r = F(13, 14)
L = sum(r**i for i in range(8))
s = [0] * (3*B)
for x in range(1, len(s)):
    s[x] = s[x//8] + x % 8


def passage(phases):
    # One price unit is 2*q. Use integer costs on every edge.
    q = 13**130 * 14**130
    half = {v: 13**(134-v) * 14**(126+v) for v in range(-54, 125)}
    cap = 2*q * F(3, 2) * L**3
    if half[111] <= cap:
        raise ArithmeticError("insufficient cutoff")
    g = [0] * B
    for x in range(B):
        g[x] = max(x+s[x], g[x-7] if x >= 7 else 0)
    n = (B+G-1)//G
    cost = [cap] * (n+1)

    def run(top, u, c, p, price):
        y = top - (top+c-u-1-2**(u%3)*p) % 7
        if y < 0:
            return
        for i in range(u, M):
            k = c-s[i]
            y = g[y]+k
            if y < 0:
                return
            if y >= B:
                cost[n] = min(cost[n], price+half[k])
                return
            price += 2*half[k]
        cost[y//G] = min(cost[y//G], price)

    # The first partial word includes a half-price entry.
    for t in range(M):
        for v in range(-H, 111):
            for p in phases:
                run(H+v, t+1, v+s[t], p, half[v])
    # Free decreases and upward rounding within each bin.
    for j0 in range(n):
        price = min(cost[j0:n])
        top = min(B-1, (j0+1)*G-1)
        for c in range(-27, 111):
            for p in phases:
                run(top, 0, c, p, price)
    D = F(cost[n], 2*q)/L**3
    z = 1/L
    j = 3+B//7
    bad = z**3 + z**j*((1+F(7*j, B))/(1-z) + F(7, B)*z/(1-z)**2)
    skipped = r**(B-H-4)/(1-r**B)
    gain = D*(1-bad)/(1+D*skipped*L**3)
    check(gain > F(88, 100))
    check(gain*(r**6+r**7-r**6/L) > 1+r/L**5)
    print("adjusted lower bound > 1+13/(14*L^5)")


def check(test):
    if not test:
        raise ArithmeticError("fourth block estimate")


def fast():
    for p in (3, 5, 6):
        x = 0
        for t in range(2, 66):
            u = x + (t-3+p-x) % 7
            x = min(j+s[j] for j in range(u, u+s[u]+1, 7))+4-s[t]
            check(x >= 0)
            p = 2*p % 7
            if x >= 512:
                break
        check(x >= 512)
        print("fast exit", t+1, x)


def digit_checks():
    r = F(5, 6)
    L = sum(r**i for i in range(8))
    def mass(x):
        if int(x) != x:
            return mass(8*x)/L
        return sum(r**s[i] for i in range(int(x)))
    for i, v, j, z in [(56, 0, 64, 1+F(1, 8)), (64, 2, 65, 3),
                        (65, 8, 72, 10), (75, 40, 128, 80),
                        (176, 512, 177, 512+F(1, 8))]:
        check(F(21, 20)*(mass(j)-mass(i)) > mass(z)-mass(v))
    print("digit bounds passed")


if __name__ == "__main__":
    digit_checks()
    fast()
    passage((3, 5, 6))
