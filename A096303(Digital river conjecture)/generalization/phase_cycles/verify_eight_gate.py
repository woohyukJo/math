"""Finite tests for EightGate.md."""

from fractions import Fraction as F

B, M, H, G = 4096, 64, 40, 25
r = F(5, 6)
L = sum(r**i for i in range(8))
s = [0] * (3*B)
for x in range(1, len(s)):
    s[x] = s[x//8] + x % 8


def passage(a, phases):
    # One price unit is 2*q. Use integer costs on every edge.
    q = 5**60 * 6**60
    half = {v: 5**(60+a+1-v) * 6**(59-a+v) for v in range(-54, 55)}
    cap = 2*q * F(3, 2) * L**3
    if half[41] <= cap:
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
        for v in range(-H, 41):
            for p in phases:
                run(H+v, t+1, v+s[t], p, half[v])
    # Free decreases and upward rounding within each bin.
    for j0 in range(n):
        price = min(cost[j0:n])
        top = min(B-1, (j0+1)*G-1)
        for c in range(-27, 41):
            for p in phases:
                run(top, 0, c, p, price)
    D = F(cost[n], 2*q)/L**3
    check(D == {1: F(226810203835676742, 194695973476929661),
                2: F(1313657522829151121, 1168175840861577966)}[a])
    z = 1/L
    j = 3+B//7
    bad = z**3 + z**j*((1+F(7*j, B))/(1-z) + F(7, B)*z/(1-z)**2)
    skipped = r**(B-H-3)/(1-r**B)
    gain = D*(1-bad)/(1+D*skipped*L**3)
    if gain <= F(21, 20):
        raise ArithmeticError("insufficient gain")
    print("cost / L^3 =", D)
    print("gain > 21/20")


def check(condition):
    if not condition:
        raise ArithmeticError("entry comparison")


def starts(a, phases):
    # Word at the raised coefficient and the same phase set.
    end = [0]*B
    for i in reversed(range(B)):
        delta = a+1-s[i]
        end = [(-i-1 if y < 0 else i+1 if y >= B else end[y])
               for y in (x+s[x]+delta for x in range(B))]
        if i > 9:
            continue
        for x in range(B):
            if (x-i+a) % 7 not in phases or end[x] > 0:
                continue
            check(i >= 3 and i <= 7 and x < 10 and 1 <= -end[x] <= 8)
            z = x
            for j in range(i, -end[x]):
                z += s[z]+a+1-s[j]
            u = -1-z
            check(0 <= u <= 8 and 28+a-1-u-s[u]-s[-end[x]] >= 10)

    n = 8**5
    ds = [0]*(n+64)
    for i in range(1, len(ds)):
        ds[i] = ds[i//8] + i % 8
    for start in (512, 513):
        for p in phases:
            x = 0
            t = start
            phase = p
            while x < n and t < n:
                u = x+(phase+t-a-x) % 7
                x = min(j+ds[j] for j in range(u, u+ds[u]+1, 7))+a+1-ds[t]
                check(x >= 0)
                phase = 2*phase % 7
                t += 1
            check(x >= n)
            print("base exit", a, start, p, t, x)


def speed():
    for j in range(1, 10):
        x, i = 0, j
        while x < 8*i and i < 100:
            x = min(t+s[t] for t in range(x, x+s[x]+1))+8-s[i]
            check(x >= 0)
            i += 1
        check(x >= 8*i and i <= 90)


if __name__ == "__main__":
    speed()
    for coefficient, group in [(1, (1, 2, 4)), (2, (3, 5, 6))]:
        passage(coefficient, group)
        starts(coefficient, group)
