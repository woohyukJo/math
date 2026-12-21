"""Reproduce the rational crossing estimate and the grid inequalities in SevenWindow.md."""

from fractions import Fraction as F

B, M, H, G = 2401, 49, 34, 25
r = F(7, 8)
L = sum(r**i for i in range(7))
s = [0] * (3*B)
for x in range(1, len(s)):
    s[x] = s[x//7] + x % 7


def passage():
    # One price unit is 2*q. Use integer costs on every edge.
    q = 7**53 * 8**49
    half = {v: 7**(56-v) * 8**(46+v) for v in range(-46, 57)}
    cap = 2*q * F(11, 10) * L**3
    if half[45] <= cap:
        raise ArithmeticError("insufficient cutoff")
    g = [0] * B
    for x in range(B):
        g[x] = max(x+s[x], g[x-6] if x >= 6 else 0)
    n = (B+G-1)//G
    cost = [cap] * (n+1)

    def run(top, u, c, p, price):
        y = top - (top+c-u-1-(-1)**u*p) % 6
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
        for v in range(-H, 45):
            for p in (2, 4):
                run(H+v, t+1, v+s[t], p, half[v])
    # Free decreases and upward rounding within each bin.
    for a in range(n):
        price = min(cost[a:n])
        top = min(B-1, (a+1)*G-1)
        for c in range(-23, 45):
            for p in (2, 4):
                run(top, 0, c, p, price)
    D = F(cost[n], 2*q)/L**3
    if D != F(2135091919900020656, 2065895540103405529):
        raise ArithmeticError("unexpected cost")
    z = 1/L
    j = 3+B//6
    bad = z**3 + z**j*((1+F(6*j, B))/(1-z) + F(6, B)*z/(1-z)**2)
    skipped = r**(B-H-3)/(1-r**B)
    gain = D*(1-bad)/(1+D*skipped*L**3)
    if gain <= F(51, 50):
        raise ArithmeticError("insufficient gain")
    print("cost / L^3 =", D)
    print("gain > 51/50")


def mass(x):
    if x < 0:
        raise ValueError(x)
    if isinstance(x, F) and x.denominator != 1:
        return mass(7*x)/L
    return sum(r**s[i] for i in range(int(x)))


def grid():
    # Each tuple is (level start, clock lower bound, level end,
    # largest possible clock with the specified digit budget below the target).
    checks = [(0, 0, 13, 13+F(2, 7)), (13, 14, 14, 14+F(2, 7)),
              (15, 21, 21, 23), (24, 49, 49, 63),
              (4, 0, 7, 1+F(2, 7)), (8, 7, 14, 10),
              (12, 49, 14, 49+F(3, 7)), (16, 56, 21, 59),
              (31, 98, 32, 98+F(1, 49))]
    for i, v, j, w in checks:
        if F(51, 50)*(mass(j)-mass(i)) <= mass(w)-mass(v):
            raise ArithmeticError((i, v, j, w))
    print("nine digit mass comparisons passed")


if __name__ == "__main__":
    passage()
    grid()
