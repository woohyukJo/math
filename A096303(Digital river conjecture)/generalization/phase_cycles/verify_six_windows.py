"""Exact checks for the three local inequalities in SixWindows.md.

Uses only the Python standard library. Run with python verify_six_windows.py.
Each time block may choose its own coefficient and phase in the relaxation.
"""

from fractions import Fraction
from heapq import heappop, heappush


def digit_sum(n):
    total = 0
    while n:
        n, digit = divmod(n, 6)
        total += digit
    return total


def require(condition):
    if not condition:
        raise ArithmeticError("crossing cost inequality failed")


def check(a, phases, p, k, m, numerator, denominator, lower, expected):
    width = 6**p
    length = 6**m
    height = 5 * (p + k) - 2
    rho = Fraction(numerator, denominator)
    L = sum(rho**i for i in range(6))
    unit = (numerator * denominator)**80
    # Full prices are multiplied by 2*unit, so half-prices are integers.
    prices = {e: numerator**(80+e) * denominator**(80-e)
              for e in range(-80, 81)}
    target = 2 * unit * L**(p-1)
    cap = 2 * target
    require(cap.denominator == 1 and prices[a-60] > cap)
    cap = int(cap)
    s = [digit_sum(i) for i in range(width)]
    start = width+1
    edges = [[] for _ in range(width+2)]

    def follow(x, j, c):
        cost = 0
        for i in range(j, length):
            increment = c - s[i]
            price = prices[a-increment]
            x += s[x] + increment
            if x < 0:
                return
            if x >= width:
                return width, cost + price
            cost += 2*price
            if cost >= cap:
                return
        return x, cost

    for x in range(width):
        if x:
            # Allow a free drop at any block boundary.
            edges[x].append((x-1, 0))
        for phase in phases:
            low = -5*p + 1
            residue = (phase + 1 - x - low) % 5
            for c in range(low+residue, 61, 5):
                if prices[a-c] >= cap:
                    break
                edge = follow(x, 0, c)
                if edge is not None and edge[0] > x:
                    edges[x].append(edge)

    for j in range(length):
        # The entry step has increment s(absolute state) + k0 - s(prefix).
        for k0 in range(-height, 61):
            first = prices[a-k0]
            if first >= cap:
                break
            c = k0 + s[j]
            for phase in phases:
                residue = (pow(2, j+1, 5)*phase + j + 2 - c) % 5
                for y in range(residue, height+k0+1, 5):
                    require(y < width)
                    edge = follow(y, j+1, c)
                    if edge is not None:
                        edges[start].append((edge[0], first + edge[1]))

    distance = [cap] * len(edges)
    distance[start] = 0
    queue = [(0, start)]
    while queue:
        cost, x = heappop(queue)
        if cost != distance[x]:
            continue
        for y, value in edges[x]:
            total = cost + value
            if total < distance[y]:
                distance[y] = total
                heappush(queue, (total, y))
    result = distance[width]

    coefficient = result / target
    require(coefficient == expected and coefficient >= lower)
    # Mass of bad cells. See the proof for the geometric tail.
    cutoff = k + width//5 + 1
    z = 1/L
    tail = z**cutoff * ((1 + Fraction(5*cutoff, width))/(1-z)
                          + Fraction(5, width)*z/(1-z)**2)
    require(tail < Fraction(1, 10**8))
    bad = z**(k+1) + tail
    skipped = rho**(width-height-a)/(1-rho**width)
    available = (1 + rho/L + rho**2/L**6 if m == 3 else 1 + L**-6)
    margin = lower*(1-bad-available*skipped/L**(p-1)) - available
    require(margin > 0)
    print(a, phases, "cost / L^(p-1) =", coefficient,
          "margin >", int(10**6*margin), "/ 10^6")


if __name__ == "__main__":
    check(2, (2, 3), 3, 2, 2, 4, 5, Fraction(107, 100), Fraction(5525, 5124))
    check(3, (1,), 4, 2, 2, 9, 11, Fraction(1025, 1000),
          Fraction(3492227937814187, 3405674267088800))
    check(3, (2,), 5, 4, 3, 3, 4, Fraction(1236, 1000),
          Fraction(1452366962221869, 1175044731270592))
