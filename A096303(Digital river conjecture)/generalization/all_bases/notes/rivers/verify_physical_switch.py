"""Small examples and exact arithmetic checks for PhysicalSwitch.

The direct orbit examples use small parameters instead of the asymptotic
slot construction. The second test checks rounding and slack with a
surrogate final drift and makes no coalescence claim at those parameters.
"""


def require(p, *why):
    if not p:
        raise AssertionError(why)


def s(b, x):
    z = 0
    while x:
        x, r = divmod(x, b)
        z += r
    return z


def physical(b, h, A, d, u, v, n, z, w, k, r, target):
    D = b-1
    m = D//(D & -D)
    Q = b**h
    tau, rem = divmod(A+1-d, D)
    require(rem == 0 and tau > 0)
    V = (b**d-1)//D
    Y = (V*b**tau-1)*Q
    Z = Y+Q
    require(s(b, Y) == A and s(b, Z) == d)
    require(pow(2, n+1, m)*(u+A)%m == pow(2, n+k, m)*(v+A)%m)
    require(0 <= w < d and (k-1)*d <= z < k*d)
    for start, before, offset, after in ((u, n+1, z, r), (v, n, w, k+r)):
        x = Y+start
        for _ in range(before):
            require(x < Z and s(b, x) == A + s(b, x-Y))
            x += s(b, x)
        require(x == Z+offset)
        for _ in range(after):
            require(Z <= x < Z+b**tau*Q and s(b, x) == d+s(b, x-Z))
            x += s(b, x)
        require(x == Z+target)
    print(f"b={b} exits={z},{w} steps={n+1+r},{n+k+r} lag={1-k}")


def nominal(b):
    # Integer parameters with t large enough for ample slack.
    h, t = 800, 12
    P = b**h
    D = b-1
    m = D//(D & -D)
    l = 1
    while pow(2, l, m) != 1 % m:
        l += 1
    X, W, d, S, R = (b**(h-18*t), b**(h-2*t), b**(h-4*t)+1, b**(22*t), b**(25*t))
    Q = S*P
    A0 = 2*P
    tests = 0
    # The drift d has residue 2. Give both offsets the designated label
    # by adjusting their final residue. Treat the two switching orders.
    for rho in range(l):
        for v0 in (P//2, P+10, A0-X):
            u = 0
            v = v0 + (pow(2, rho, m)-1-v0)%m
            gap = v-u
            k0 = (A0+W//2+X//2-gap)//d
            k = k0+(1-rho-k0)%l
            Astar = gap+k*d-X//2
            require(A0+W//3 <= Astar <= A0+2*W//3)
            for z in (R, X//32):
                n = (Q+z-v)//Astar
                n += (-n)%l
                A = (Q+z-v)//n
                A += (1-A)%D
                require(A0 <= A <= A0+W and abs(A-Astar) <= X//100)
                require((v+A-2**rho*(u+A))%m == 0)
                require((pow(2, n+k, m)*(v+A)-pow(2, n+1, m)*(u+A))%m == 0)
                require(0 < k < 5*P//d and (A+1-d)%D == 0)
                error = (n+1)*D*(h+22*t)
                require(error*100 < R)
                for dy in (-z//20, 0, z//20):
                    high = v+dy+n*A-Q
                    low = u+dy+(n+1)*A-Q
                    require(0 <= high <= X-error and high-A+error < 0)
                    require(k*d-X <= low <= k*d-error and low-A+error < 0)
                tests += 1

        # Here both visit the second block on the same step.
        gap0 = P//3
        gap = gap0 + (pow(2, rho, m)-1-gap0)%m
        k = gap//d + (rho-gap//d)%l
        gap = k*d-X//2
        gap += (pow(2, rho, m)-1-gap)%m
        n = (Q+R)//(A0+W//2)
        A = (Q+R)//n
        A += (1-A)%D
        error = n*D*(h+22*t)
        low = n*A-Q
        high = gap+n*A-Q
        require(A0 <= A <= A0+W)
        require(0 < low < X-error and k*d-X < high < k*d-error)
        require(high-A+error < 0)
        require((pow(2, n-k, m)*(gap+A)-pow(2, n, m)*A)%m == 0)
        tests += 1
    return tests


if __name__ == "__main__":
    examples = (
        (2, 8, 36, 13, 2, 18, 6, 24, 1, 2, 15, 284),
        (3, 5, 40, 15, 6, 22, 5, 29, 3, 2, 14, 309),
        (4, 4, 53, 15, 2, 26, 4, 41, 1, 3, 8, 215),
        (5, 4, 59, 24, 6, 31, 9, 44, 4, 2, 26, 884),
        (6, 4, 95, 16, 2, 47, 12, 78, 1, 5, 14, 420),
        (7, 4, 55, 20, 0, 18, 36, 54, 2, 3, 30, 960),
        (8, 3, 103, 27, 1, 68, 4, 46, 7, 2, 20, 804),
        (9, 3, 59, 28, 2, 29, 10, 76, 4, 3, 7, 356),
        (10, 3, 171, 37, 6, 87, 5, 104, 11, 3, 9, 542),
        (11, 3, 86, 27, 0, 28, 13, 77, 1, 3, 30, 1359))
    for row in examples:
        physical(*row)
    print("Rounding and interval tests:", sum(nominal(b) for b in range(2, 27)))
