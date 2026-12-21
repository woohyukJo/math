"""Finite inputs for EightExit.md. Run with plain Python."""
from fractions import Fraction as F

B = 4096
D = [0]*(8*B+1)
for i in range(1, len(D)):
    D[i] = D[i//8]+i%8
PH = {1: (1, 2, 4), 2: (3, 6, 5)}


def check(x):
    if not x:
        raise ArithmeticError("failed finite comparison")


def cost(a):
    r = F(22, 25)
    L = sum(r**i for i in range(8))
    powers = [r**j for j in range(22)]
    jumps = [0]
    for j in range(1, 513):
        g = min(i for i in range(j, j+4) if (i-1) % 7 in PH[a])
        jumps.append(r**(a-g))
    C = [0]
    for i in range(1, 512):
        C.append(min(C[i-j]+powers[D[i-j]]*jumps[j] for j in range(1, i+1)))
    E = []
    b = jumps[7]
    m = b*r**7
    for k in range(3, 6):
        def loss(t):
            h = max(0, min(jumps[t+1], r**(a-3)*(r**(-t)-r**(-2))))
            return C[t]-r**(7*k-1)*h
        E.append(max(map(loss, range(64))))
    check(1-r**62 >= r**2)
    check(b+m*F(64, 7) < r**(35+a-2-64))
    check(m/7 < r**(35+a-2-64)*(1/r-1))
    check(F(8, 3)*(1-r) > m/7)
    val = C[-1]/L**2-(L-1)*sum(E[k-3]/L**k for k in range(3, 6))
    val -= L**-5*(b+m*(6+1/(L-1)))
    check(val > F(1007, 1000))
    check(1+r/L**4+jumps[1]/L**6 < F(1007, 1000))
    print("cost", a, float(val))


def high(a, p, floor, size):
    x = peak = floor
    for i in range(size):
        y = max(x, floor)
        y -= (y-i+a-1-p) % 7
        x = max(z+D[z] for z in range(y, max(-1, y-36), -7))+a-D[i]
        peak = max(peak, x)
        check(peak < 8*B)
        p = 2*p % 7
    return x, peak


def bounds():
    G = [0]
    for i in range(1, 750):
        G.append(max(G[-1], i+D[i]))
    for H, V, low in [(63, 105, 28), (126, 226, 70), (350, 609, 133),
                      (511, 674, 357), (64, 162, None), (512, 740, None)]:
        x = V
        for j in reversed(range(B)):
            x = max(H, G[x]-int(low is not None)-D[j])
            check(x <= V)
        if low is not None:
            x = V
            for j in range(7):
                x = G[x]-low+D[j]
                if x < 0:
                    break
            check(x < 0)
    for c in PH:
        for p in PH[c]:
            end, peak = high(c-1, p, 140, 8*B)
            check(end <= 133 and peak <= 1200)
            end, peak = high(c, p, 120, B)
            check(end < B and peak < 2*B)
    print("peak and return tests passed")


def local(a):
    # At each clock record the time of the first exit, negative for a lower exit.
    end = [0]*B
    for i in reversed(range(B)):
        dis = a-D[i]
        end = [(-i-1 if z < 0 else i+1 if z >= B else end[z])
               for z in (x+D[x]+dis for x in range(B))]
        if i <= 17:
            for x in range(B):
                if (x-i+a-1) % 7 not in PH[a]:
                    continue
                if i >= 10:
                    if x >= 400:
                        check(end[x] > 0)
                elif end[x] <= 0:
                    check(x < 10)
                    check(i >= 2 and -end[x] in (range(1, 9) if i <= 8 else range(1, 17)))
                    if i <= 8:
                        check(x < 10)
                    # Restore above the boundary on the first subsequent step.
                    y = x
                    for t in range(i, -end[x]):
                        y += D[y]+a-D[t]
                    r = -1-y
                    check(0 <= r <= 8)
                    back = (28 if i <= 8 else 518)+a-2-r-D[r]-D[-end[x]]
                    check(back >= (10 if i <= 8 else 400))
    print("aligned exits", a)


def last(a):
    target = 8*B
    allowed = {1: {(39, 5), (44, 7), (47, 3)},
               2: {(378, 5), (405, 12), (416, 2)}}
    for r in range(106):
        x = -1-r
        if (x+a-1) % 7 not in PH[a]:
            continue
        for i in range(target):
            check(x >= -target)
            x += (D[x] if x >= 0 else 34-D[-1-x])+a-D[i]
            if x >= target:
                break
        check((target-i-1, x-target) in allowed[a])
    print("last block", a)


if __name__ == "__main__":
    bounds()
    for c in PH:
        cost(c)
        local(c)
        last(c)
