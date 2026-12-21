"""Independent check of the short octal restart and line tests."""
from collections import defaultdict


def digits(n):
    return sum(map(int, oct(n)[2:]))


def first_ready(a, i, residue):
    # Retain all starts that have yet to reach an aligned boundary.
    states = defaultdict(set)
    for x in range(576):
        states[(x-i+a) % 7].add(x)
    live = states[residue]
    while i <= 545:
        bound = (i+63)//64*64
        live = {x for x in live if x < bound}
        if not live:
            return i
        live = {x+digits(x)+a+1-digits(i) for x in live}
        if min(live) < 0:
            raise ArithmeticError((a, i, "negative exit"))
        i += 1
    raise ArithmeticError("no ready boundary")


def catch(i):
    x = 0
    while x < 8*i and i < 90:
        x = min(y+digits(y) for y in range(x, x+digits(x)+1))+8-digits(i)
        if x < 0:
            raise ArithmeticError("negative height")
        i += 1
    if x < 8*i:
        raise ArithmeticError("line missed")
    return i


if __name__ == "__main__":
    times = [catch(i) for i in range(10)]
    if times[1] > 10 or max(times[:5]) > 26:
        raise ArithmeticError(times)
    print("line times", times)
    for a, residues in [(1, [1, 2, 4]), (2, [3, 5, 6])]:
        for i in (64, 65):
            print(a, i, [first_ready(a, i, p) for p in residues])
    # Decreasing clock with restoration before subtracting the digit cost.
    x = 49
    for j in reversed(range(64)):
        x = max(0, max(19, max(y+digits(y) for y in range(x+1)))-1-digits(j))
        if x > 49:
            raise ArithmeticError((j, x))
    print("reverse endpoint", x)
