"""Finite arithmetic for HeightDensity. All graph examples are synthetic."""

from collections import Counter
from math import gcd
from random import Random

from verify_record_runs import factors


def mod_checks(b, ell, rng, stats):
    g,u = factors(b,ell)
    h = ell+5
    Q = pow(b,h-1,ell)
    assert Q % g == 0
    for _ in range(25):
        j1,j2 = sorted(rng.sample(range(3,21),2))
        delta = j2-j1
        a1,a2 = rng.randrange(ell),rng.randrange(ell)
        if rng.randrange(2) and delta % g == 0:
            a2 = a1+delta*(b-1+pow(Q,-1,u))
        p2 = rng.randrange(ell)
        p1 = (p2+delta*(b*Q+1)) % ell
        z1 = (p1+(j1+a1-1)*Q) % ell
        z2 = (p2+(j2+a2-1)*Q) % ell
        rhs = (delta % g == 0 and
               (a2-a1-delta*(b-1+pow(Q,-1,u))) % u == 0)
        assert (z1 == z2) == rhs
        stats["equal tags"] += int(rhs)
        stats["tag comparisons"] += 1

    def periodic(w, cutoff):
        residues = []
        x = 1 % u
        while x not in residues:
            residues.append(x)
            x = (x*pow(b,-1,u)) % u
        count = 0
        for q in residues:
            for t in range(g,cutoff,g):
                y = t*(b-1+q) % u
                if min(y,u-y) <= 2*w:
                    count += 1
                    break
        other = sum(any((t*(b-1+pow(b,-n,u))-d) % u == 0
                        for t in range(g,cutoff,g) for d in range(-2*w,2*w+1))
                    for n in range(len(residues)))
        assert count == other
        stats["period counts"] += 1
    periodic(1,5)


def losses(b, rng, stats):
    size = 5*b
    graph = []
    for _ in range(4):
        n = rng.randrange(b//3, b)
        graph.extend([-1]+list(range(len(graph),len(graph)+n-1)))
    while len(graph) < size:
        graph.append(rng.randrange(len(graph)+1))
    roots = set()
    for point in range(size):
        seen = set()
        z = point
        while z not in seen and graph[z] >= 0:
            seen.add(z)
            z = graph[z]
        if graph[z] < 0 and len(seen) >= b//4:
            roots.add(z)
    image = {z for z in graph if z >= 0}
    initial = len(image)
    for _ in range(b-3):
        image = {graph[v] for v in image if graph[v] >= 0}
    assert 5*(initial-len(image)) >= b*len(roots)
    stats["charged components"] += len(roots)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rand = Random(52)
    tally = Counter()
    for radix in range(4,85):
        for length in range(1,radix):
            mod_checks(radix,length,rand,tally)
    for radix in range(50,350,3):
        losses(radix,rand,tally)
    print(dict(tally))
