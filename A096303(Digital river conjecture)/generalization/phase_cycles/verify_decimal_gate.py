"""Lower comparisons for DecimalGate.md."""


def check(test):
    if not test:
        raise ArithmeticError("lower comparison")


s = [0]*100100
for i in range(1, len(s)):
    s[i] = s[i//10]+i%10


def fast():
    times = []
    for t in range(1, 12):
        x = 0
        while x < 10*t and t <= 132:
            x = min(y+s[y] for y in range(x, x+s[x]+1))+10-s[t]
            check(x >= 0)
            t += 1
        check(x >= 10*t and t <= 132)
        times.append(t)
    print("speed ten", times)


def delayed():
    for j in [1000, 1001]:
        times = []
        for p in (1, 2, 4, 5, 7, 8):
            x = 0
            for t in range(j, 100000):
                y = x + (p+t-2-x) % 9
                x = min(z+s[z] for z in range(y, y+s[y]+1, 9))+3-s[t]
                check(x >= 0)
                if x >= 100000:
                    break
                p = 2*p % 9
            check(x >= 100000 and t+1 <= 93401)
            times.append(t+1)
        print("delayed", j, times)


if __name__ == "__main__":
    fast()
    delayed()
