"""Lower transfer and lag calculations for EightEarly.md and EightCycle.md."""


def check(test):
    if not test:
        raise ArithmeticError("transfer check failed")


s = [0]*33000
for i in range(1, len(s)):
    s[i] = i % 8 + s[i//8]


def reverse():
    g = [0]
    for i in range(1, 1000):
        g.append(max(g[-1], i+s[i]))
    for m in range(2, 74):
        H = 7*m
        high = H
        for _ in range(2):
            x = high
            for i in reversed(range(4096)):
                x = max(H, g[x]-7-s[i])
                high = max(high, x)
            if not _:
                v = high
        check(v == high and v < 8**m)
        x = v
        for j in (0, 1):
            x = g[x]-H-7+s[j]
            if x < 0:
                break
        check(x < 0)
    print("reverse bounds passed")


def lower(a, start, p, target, stop):
    x = 0
    for t in range(start, stop):
        u = x + (p-a+1+t-x) % 7
        x = min(y+s[y] for y in range(u, u+s[u]+1, 7))+a-s[t]
        check(x >= 0)
        if x >= target:
            return t+1, x
        p = p*2 % 7
    raise ArithmeticError("no exit")


def lag():
    B = 4096
    end = list(range(B))
    for t in reversed(range(B)):
        end = [end[z] if 0 <= z < B else -1
               for z in (x+s[x]+1-s[t] for x in range(B))]
        for x in range(141):
            if (x-t) % 7 in (1, 2, 4):
                check(end[x] <= 140)
    for p in (1, 2, 4):
        peak = x = 140
        for i in range(7*B):
            y = max(140, x)
            y -= (y-i-1-p) % 7
            x = max(z+s[z] for z in range(y, y-36, -7))-s[i]
            p = 2*p % 7
            peak = max(peak, x)
            check(peak <= 1200)
        check(x <= 140)
    print("lag bound passed")


if __name__ == "__main__":
    reverse()
    for a, target, stop in [(4, 512, 68), (3, 32768, 12288)]:
        for start in range(5):
            print(a, start, [lower(a, start, p, target, stop) for p in (1, 2, 4)])
    lag()
