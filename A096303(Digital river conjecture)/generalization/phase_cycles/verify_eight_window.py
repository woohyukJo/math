"""Exact local costs and digit inequalities in EightWindow.md."""
from fractions import Fraction as F

B, M, H, G = 4096, 512, 40, 128
s = [0]*(3*B)
for x in range(1, len(s)):
    s[x] = s[x//8] + x % 8


def check(test):
    if not test:
        raise ArithmeticError("window inequality failed")


def passage():
    r = F(7, 8)
    L = sum(r**j for j in range(8))
    q = 7**70 * 8**70
    half = {k: 7**(73-k)*8**(67+k) for k in range(-61, 72)}
    cap = int(3*q*L**3)
    check(half[51] > cap)
    n = B//G
    cost = [cap]*(n+1)
    moves = [i+s[i] for i in range(B)]

    def run(y, u, c, price):
        for t in range(u, M):
            k = c-s[t]
            y = moves[y]+k
            if y < 0:
                return
            price += half[k]
            if price >= cost[n]:
                return
            if y >= B:
                cost[n] = price
                return
            price += half[k]
        cost[y//G] = min(cost[y//G], price)

    for u in range(M):
        for v in range(-H, 51):
            c = v+s[u]
            for y in range(H+v+1):
                if (y+c-u-2) % 7 in (1, 2, 4):
                    run(y, u+1, c, half[v])
    for j in range(n):
        price = min(cost[j:n])
        for y in range(G*j, G*(j+1)):
            for c in range(-27, 51):
                if (y+c-1) % 7 in (1, 2, 4):
                    run(y, 0, c, price)
    D = F(cost[-1], 2*q)/L**3
    check(D == F(6192957350632729748, 5935607703453229215))
    z = 1/L
    j = 588
    bad = z**3 + z**j*((1+F(7*j, B))/(1-z)+F(7, B)*z/(1-z)**2)
    skipped = r**(B-H-3)/(1-r**B)
    gain = D*(1-bad)/(1+D*skipped*L**3)
    print("normalized cost", D, "gain", float(gain))
    check(gain > F(51, 50))


def grid(r, factor, tests):
    L = sum(r**j for j in range(8))
    def mass(x):
        if int(x) != x:
            return mass(8*x)/L
        return sum(r**s[i] for i in range(int(x)))
    for i, v, j, w in tests:
        check(factor*(mass(j)-mass(i)) > mass(w)-mass(v))
    print("passed", len(tests), "mass comparisons")


if __name__ == "__main__":
    grid(F(5, 6), F(21, 20), [(14, 64, 16, 64+F(2, 8)),
                              (18, 72, 24, 74), (26, 88, 32, 90)])
    grid(F(7, 8), F(51, 50), [
        (0, 0, 13, 13+F(2, 8)), (13, 14, 16, 16+F(2, 8)),
        (17, 24, 24, 26), (27, 56, 64, 80),
        (5, 0, 8, 1+F(2, 8)), (9, 8, 16, 11),
        (14, 64, 16, 64+F(3, 8)), (18, 72, 24, 75),
        (36, 128, 37, 128+F(1, 64))])
    passage()
