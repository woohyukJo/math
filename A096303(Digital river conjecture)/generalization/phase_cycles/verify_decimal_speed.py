"""Finite tests for DecimalSpeed.md."""

from fractions import Fraction as F

B, M, H, G = 10000, 100, 52, 20
r = F(7, 8)
L = sum(r**i for i in range(10))
s = [0] * (3*B)
for x in range(1, len(s)):
    s[x] = s[x//10] + x % 10


def passage():
    phases = (1, 2, 4, 5, 7, 8)
    # One price unit is 2*q. Use integer costs on every edge.
    q = 7**80 * 8**80
    half = {v: 7**(85-v) * 8**(75+v) for v in range(-70, 79)}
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
    z = 1/L
    j = 3+B//9
    bad = z**3 + z**j*((1+F(9*j, B))/(1-z) + F(9, B)*z/(1-z)**2)
    skipped = r**(B-H-5)/(1-r**B)
    gain = D*(1-bad)/(1+D*skipped*L**3)
    check(D == F(34128741591694793227997386,33027614159156112483590625))
    print("gain",float(gain),"cost",D)
    check(gain>F(41,40) and gain/r>F(1173,1000))

def check(x):
    if not x:raise ArithmeticError("window check failed")

# Marks: m uses the mass inequality, s uses a translated speed.
GRID4 = """
1,1m 2,4s 10,20m 18,100s 20,101m 21,104s 30,120m
40,150s 100,300m 170,1000s 190,1008m 201,1020m 202,1023s 210,1040m
216,1100s 220,1102m 221,1105s 222,1110m 230,1120m 239,1130m 242,1133m
243,1136s 244,1140m 250,1150m 260,1180s 262,1200s 273,1205m 280,1210m
293,1216m 300,1300m 370,2000s 401,2012m 402,2015s 403,2020m 410,2030m
420,2060s 423,2090s 500,2200m 509,2210m 512,2213m 513,2216s 514,2220m
520,2230m 530,2260s 532,2280s 600,2400m 700,2700s 730,3000s 733,3001m
"""
GRID5 = """
10,2m 11,10s 20,20m 29,30m 32,33m 33,40s 40,50m
45,100s 60,107m 61,110s 100,200m 179,990s 200,1010m 209,1020m
212,1023m 213,1030s 220,1040m 226,1100s 300,1200m 309,1210m 312,1213m
313,1220s 320,1230m 324,1270s 400,1400m 460,2000s
"""

def grid(a, k, path, x0):
    M = [F(0)]
    for x in range(3001):
        M.append(M[-1]+r**s[x])
    check(F(113,100)*(M[100]-M[46]) > M[210]-M[200])
    i, v = x0, 0
    for item in path.split():
        j, w = map(int, item[:-1].split(','))
        check(j > i and w > v)
        if item[-1] == 'm':
            d = s[j]+a-2
            z = w-1
            while s[z] > d:
                z -= 1
            b, f = divmod(d-s[z], 9)
            top = M[z]+r**s[z]*(1-(1-M[f]/L)*(r**9/L)**b)
            check(k*(M[j]-M[i]) > top-M[v])
        else:
            check(item[-1] == 's')
            c = a+s[i]-s[v]
            if c == 4 and a == 4:
                check((j-i) in [1, 10, 100])
                check(w-v <= 3*(j-i))
                check(s[j] == s[i]+1)
            else:
                check(c < a and w-v <= 10*(j-i))
            check(all(s[i+y] == s[i]+s[y] for y in range(j-i)))
            check(all(s[v+t] == s[v]+s[t] for t in range(w-v)))
        i, v = j, w
    print("grid", a, i, v)
    if a == 4:
        check(i < 1000 and v > 3000)
    else:
        check((i,v) == (460,2000))
        check(k*r**s[i] > r**s[v]/L**2)


if __name__ == "__main__":
    grid(4,F(1173,1000),GRID4,0)
    grid(5,F(41,40),GRID5,6)
    passage()
