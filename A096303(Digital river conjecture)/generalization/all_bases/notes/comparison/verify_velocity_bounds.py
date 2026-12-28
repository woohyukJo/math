"""Uniform sign speeds and drops by counting traversals of one strip."""
from fractions import Fraction as Q
from itertools import accumulate
from bisect import bisect_right
from math import factorial

S = 2**128
DEPTH = 48
PARTS = 16


def grid_points():
    return [0]+[j*S//((2**k)*PARTS) for k in range(DEPTH, 0, -1)
                for j in range(PARTS if k == DEPTH else PARTS+1, 2*PARTS+1)]


def positive_counts(h=6):
    # The values in 'gain' are lower bounds in units of 1/S.
    grid = grid_points()
    assert sorted(set(grid)) == grid and grid[-1] == S
    gains = [min(3*x, S)*S//(6*S+min(3*x, S)) for x in grid]
    rates = []
    for j in range(1, h+1):
        radius = S//3 if j == 1 else S-(S >> (j-1))
        speed = [0]*len(grid)
        for i in range(1, len(grid)):
            if not gains[i] or grid[i] > radius:
                speed[i] = speed[i-1]
                continue
            # Count with a constant lower increment until the next node.
            count, x = 2, grid[i]
            while x < S+grid[i]:
                k = bisect_right(grid, x)-1
                edge = grid[k+1] if k+1 < len(grid) else S+grid[i]
                steps = (edge-x+gains[k]-1)//gains[k]
                x += steps*gains[k]
                count += steps
            speed[i] = max(speed[i-1], S//count)
        rates.append({k: speed[grid.index(S >> k)] for k in range(DEPTH+1)})
        target = S-(S >> j)
        inc = [(min(grid[i+1], target)-min(grid[i], target))*speed[i]//(S+speed[i])
               for i in range(len(grid)-1)]
        gains = [0]+list(accumulate(inc))
    return rates


def drop_counts(rates, h=5, depth=32, extra=None):
    # Values here are upper bounds on the reciprocal drop.
    previous = [1]*(depth+1)
    result = []
    for j in range(1, h+1):
        delta = max(Q(17, 24)**j/factorial(j), Q(15, 8)-Q(j+1, 2))
        if extra is not None:
            delta = max(delta, extra[j])
        B = max(2+Q(j+1, 2), 1+(1+Q(j+1, 2))/delta)
        new = []
        for k in range(depth+1-j):
            r = Q(1, 2**k)
            if k == 0:
                integral = Q(7, 10)*previous[0]
            else:
                integral = 2*r*previous[k]
                integral += sum(Q(2, 2**m)*previous[m] for m in range(2, k+1))
                integral += Q(7*k, 10)*previous[1]
            time = (2+(3+Q(7*(k+1), 10))/delta+B*integral
                    +r*previous[k+1]/2)
            val = max(time, Q(S, rates[j-1][k+1]))
            new.append(-(-val.numerator//val.denominator))
        previous = new
        result.append(new)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rates = positive_counts()
    assert min(row[20] for row in rates[:5]) >= S >> 17
    assert min(row[19] for row in rates[:6]) >= S >> 18
    drops = drop_counts(rates)
    powers = [7, 12, 18, 27, 39]
    for j, p in enumerate(powers):
        assert drops[j][24] <= 2**p
    print("speed lower bounds through 5 at 2**-20 and through 6 at 2**-19 passed")
    print("reciprocal drops at 2**-24", [row[24] for row in drops])
