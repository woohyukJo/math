"""Finite checks of the rotation and drift change in CrossingWindows.

This checks entrance into the selected rows. The drift used as the grid
spacing is arbitrary here. We do not assume that it satisfies SingleDrift.
"""

from collections import Counter
from math import gcd


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def ceildiv(x, y):
    return (x+y-1)//y


def digits(b, x):
    s = 0
    while x:
        x, a = divmod(x, b)
        s += a
    return s


def rotation(d, other, Q, N):
    for q in range(1, N+1):
        p = (q*other + d//2)//d
        if abs(q*other-p*d)*N <= d:
            if q <= Q:
                return None
            require(gcd(p, q) == 1)
            return p, q
    raise AssertionError("pigeonhole failure")


def run(b, stats):
    D = b-1
    m = D//(D & -D)
    l = 1
    while pow(2, l, m) != 1 % m:
        l += 1
    J = 10**14
    d = J+3141
    T = 0
    while b**(T+1) <= J:
        T += 1
    W = d//4
    Q = ceildiv(32*l*d, W)
    N = 10*Q
    K = 100*l*N
    require(100*l*N*D*(2*T+5) <= W)
    for other in (d, d+1, J//2, 2*J, J*19//17,
                  J*147329//100000, J*1377481//1000000):
        trial = rotation(d, other, Q, N)
        if trial is None:
            stats["excluded"] += 1
            continue
        stats["retained"] += 1
        p, q = trial
        require(q>Q and q<=N and N*abs(p*d-q*other)<=d)
        for x in (0, 2, J, K*d//9):
            for r in range(l):
                rho = (pow(2, r, m)*(x+other)-other) % m
                # Choose the index from the nominal arithmetic progression.
                for a in range(q):
                    n = r+l*(N+a)
                    target = x+n*other
                    k = l*ceildiv(target, l*d)
                    if 2*W <= 4*(k*d-target) <= 3*W:
                        break
                else:
                    raise AssertionError(("miss", b, x, r, other))
                require(1<=k<=K and n<=2*l*N)
                for gap in (0, m, m*((W//8)//m)):
                    y = x+gap
                    for _ in range(n):
                        y += other+digits(b, y)
                    require(k*d-W<=y<=k*d and y % m == rho, b, x, gap)
                    require(0<=y-target-gap<=W//50)
                    stats["landings"] += 1


if __name__ == "__main__":
    counts = Counter()
    for base in (2, 4, 6, 7, 8, 9, 10):
        run(base, counts)
    print(dict(counts))
