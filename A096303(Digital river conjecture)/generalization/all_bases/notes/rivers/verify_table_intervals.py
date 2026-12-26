"""Finite test for the ordered interval criterion on synthetic tables."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random


def ratios(data):
    ell = len(data)
    table = {}
    for i,j in combinations(range(ell),2):
        left,right = (i,j) if data[i] <= data[j] else (j,i)
        gap = data[right]-data[left]
        table[i,j] = tuple(Fraction(k,gap)
                           for k in range((right-left)%ell,gap,ell))
    return table


def subset_value(data, table, r, t):
    return max(min([v for pair in combinations(S,2)
                    for v in table[pair] if v > t]+[Fraction(1)])
               for S in combinations(range(len(data)),r))


def graph_value(data, table, r, t):
    ell = len(data)
    edge_at = {}
    for pair, values in table.items():
        for v in values:
            if v > t:
                edge_at.setdefault(v,[]).append(pair)
                break
    graph = [set() for _ in data]
    for v in sorted(edge_at):
        for i,j in edge_at[v]:
            graph[i].add(j)
            graph[j].add(i)
        if not any(all(j not in graph[i] for i,j in combinations(S,2))
                   for S in combinations(range(ell),r)):
            return v
    return Fraction(1)


def test(data_list, stats):
    ell = len(data_list[0])
    tables = [ratios(data) for data in data_list]
    x = Fraction(0)
    for r in range(ell,1,-1):
        ys = []
        for data, table in zip(data_list, tables):
            y = subset_value(data,table,r,x)
            assert y == graph_value(data,table,r,x)
            assert y >= x
            ys.append(y)
            stats["ordered tests"] += 1
        x = min(ys)
    stats["criteria below one" if x < 1 else "inconclusive"] += 1


def origins(b, stats):
    h = 4
    C, D, P = 2,b-1,b**h
    for i in range(b-4):
        for j in range(i, b-1):
            before = P-D*h-C-i
            assert before-(j-i) == P-D*h-C-j
            digit = D-(j-i)
            assert digit >= 0
            stats["origin translations"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    generator = Random(53)
    counts = Counter()
    for length in range(2,9):
        for cap in (2, 2*length, length**2, length**3):
            for _ in range(8):
                test([[generator.randint(1,cap) for i in range(length)] for j in range(3)], counts)
    for radix in range(5,50):
        origins(radix,counts)
    print(dict(counts))
