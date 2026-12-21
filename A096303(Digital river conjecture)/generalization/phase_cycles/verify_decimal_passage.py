"""Finite tests for DecimalPassage.md."""

from fractions import Fraction as F

B, M, H, G = 10000, 100, 52, 64
r = F(7, 8)
L = sum(r**i for i in range(10))
s = [0] * (3*B)
for x in range(1, len(s)):
    s[x] = s[x//10] + x % 10


def passage():
    phases = (1, 2, 4, 5, 7, 8)
    # One price unit is 2*q. Use integer costs on every edge.
    q = 7**80 * 8**80
    half = {v: 7**(84-v) * 8**(76+v) for v in range(-70, 79)}
    cap = 2*q * F(3, 2) * L**3
    if half[61] <= cap:
        raise ArithmeticError("insufficient cutoff")
    g = [0] * B
    for x in range(B):
        g[x] = max(x+s[x], g[x-9] if x >= 9 else 0)
    n = (B+G-1)//G
    cost = [cap] * (n+1)

    def run(top, u, c, p, price):
        y = top - (top+c-u-1-2**(u%6)*p) % 9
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
        for v in range(-H, 61):
            for p in phases:
                run(H+v, t+1, v+s[t], p, half[v])
    # Free decreases and upward rounding within each bin.
    for j0 in range(n):
        price = min(cost[j0:n])
        top = min(B-1, (j0+1)*G-1)
        for c in range(-35, 61):
            for p in phases:
                run(top, 0, c, p, price)
    D = F(cost[n], 2*q)/L**3
    if D != F(201383865886565180051401951, 176147275515499266579150000):
        raise ArithmeticError('unexpected price')
    z = 1/L
    j = 3+B//9
    bad = z**3 + z**j*((1+F(9*j, B))/(1-z) + F(9, B)*z/(1-z)**2)
    skipped = r**(B-H-4)/(1-r**B)
    gain = D*(1-bad)/(1+D*skipped*L**3)
    if gain <= F(113, 100) or D*(1-bad-z**2)/(1+D*skipped*L**3) <= 1+r/L**2:
        raise ArithmeticError("insufficient gain")
    print("cost / L^3 =", D)
    print("gain > 1.13")



EXPECTED = {1: (672, 0), 2: (747, 3), 4: (746, 16),
            5: (744, 10), 7: (762, 6), 8: (742, 3)}


def approach():
    for p in EXPECTED:
        phase = p
        x = peak = 240
        for t in range(10000):
            y = max(x, 240)
            y -= (y-t+1-phase) % 9
            x = max(j+s[j] for j in range(y, y-46, -9))+2-s[t]
            phase = phase*2 % 9
            peak = max(peak, x)
            if peak >= 20000:
                raise ArithmeticError("excessive peak")
        if x >= 10000:
            raise ArithmeticError("insufficient return")
        print("phase, endpoint, peak", p, x, peak)


def final_word():
    size = 100000
    sums = [0]*size
    for j in range(1, size):
        sums[j] = sums[j//10]+j % 10
    count = 0
    for r in range(149):
        p = -r % 9
        if p not in EXPECTED:
            continue
        x = -1-r
        for t in range(size):
            if x < -size:
                raise ArithmeticError("left the lower chart")
            x += (sums[x] if x >= 0 else 44-sums[-1-x])+2-sums[t]
            if x >= size:
                break
        if (size-1-t, x-size) != EXPECTED[p]:
            raise ArithmeticError((p, r, t, x))
        count += 1
    print("deficits checked", count)


if __name__ == "__main__":
    passage()
    approach()
    final_word()
