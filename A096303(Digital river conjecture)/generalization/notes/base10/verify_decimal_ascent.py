"""Independent decimal lower-bound checks with direct digit sums."""
from itertools import accumulate


def digit(x):
    return sum(map(int, str(x)))


def need(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def local():
    cases = dips = 0
    for c in range(2, 6):
        for start in range(24):
            threshold = 5 if start <= 11 else 18
            for x in range(27):
                if (x-start+c-1) % 3 == 0 or (start > 11 and x < threshold):
                    continue
                cases += 1
                k = (0 if x >= threshold or start <= 1 or (start == 2 and c >= 3)
                     else 18 if start <= 3 else 27 if start <= 4 else 36)
                y = x
                for i in range(start, 100):
                    y += digit(y)+c-digit(i)
                    if y >= 100:
                        break
                    if y < 0:
                        dips += 1
                        r = -1-y
                        z = k+c-r-digit(r)-digit(i+1)-2
                        need(k >= 18 and i+2 <= 23 and r < 100 and
                             z >= (5 if i+2 <= 11 else 18), c, start, x)
                        break
                else:
                    raise ArithmeticError((c, start, x))
    print(cases, "local cases,", dips, "recoveries")


def reverse():
    g = list(accumulate((x+digit(x) for x in range(2000)), max))
    for m, bound, delay in ((2, 21, 3), (3, 58, 4)):
        x = 0
        k = 9*m
        for t in reversed(range(10**m)):
            x = max(0, max(k-2, g[x])-2-digit(t))
            need(x <= bound, m, t, x)
        x = bound
        for t in range(delay):
            x = g[x]+digit(t)-k-1
            if x < 0:
                break
        need(x < 0, m, delay)
    for floor, limit, loss in [(100, 148, 2), (100, 224, 1), (1000, 1287, 1)]:
        x = limit
        for t in reversed(range(1000)):
            x = max(floor, g[x]-digit(t)-loss)
            need(x <= limit, floor, limit, loss, t)
        print("reverse", floor, limit, loss, "endpoint", x)
    need(sum(map(digit, range(11))) == 46)


if __name__ == "__main__":
    local()
    reverse()
