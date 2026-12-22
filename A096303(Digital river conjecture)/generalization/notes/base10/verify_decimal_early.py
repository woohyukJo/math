"""Tables for the decimal lower bounds in DecimalEarly.md."""

s = [0]*100100
G = [0]*len(s)
for x in range(1, len(s)):
    s[x] = s[x//10]+x%10
    G[x] = max(G[x-1],x+s[x])


def check(v):
    if not v:
        raise ArithmeticError("lower estimate")


def ceilings():
    for k in range(2,112):
        H = 9*k
        v = H
        for run in range(2):
            x = v
            for j in reversed(range(1000)):
                x = max(H, G[x]-12-s[j])
                v = max(v, x)
            if not run:
                bound = v
        check(v == bound and v < 10**k)
        x = v
        for j in (0,1):
            x = G[x]-H-10+s[j]
            if x < 0:
                break
        check(x < 0)
    print("reverse tests passed")


def lower(a, clock, target, stop, p):
    x = 0
    for t in range(clock,stop):
        n = x+(t+1-a+p-x) % 9
        x = min(y+s[y] for y in range(n,n+s[n]+1,9))+a-s[t]
        check(x >= 0)
        if x >= target:
            return (t+1,x)
        p = 2*p % 9
    raise ArithmeticError("target missed")


if __name__ == "__main__":
    ceilings()
    for a, clock, target, stop in [(6,2,1000,102),(5,2,100000,30000)]:
        print(a,[lower(a,clock,target,stop,p) for p in (1,2,4,5,7,8)])
