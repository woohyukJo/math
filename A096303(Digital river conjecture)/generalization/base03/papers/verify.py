"""Finite inputs to the ternary proof candidate. Python 3.10+, no packages.
All ranges are generated here. No orbit or table is loaded from disk.
"""
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def ternary(n):
    assert n >= 0
    r = 0
    while n:
        n, a = divmod(n, 3)
        r += a
    return r


N = 3**11
s = [0] * (N+1)
G = [0] * (N+1)
for x in range(1, N+1):
    s[x] = s[x//3] + x % 3
    G[x] = max(G[x-1], x+s[x])


def reverse():
    # (floor, coefficient, exponent, boundary, peak)
    for H, c, a, B, U in [(512, 1, 5, 804, 1395),
                           (512, 2, 8, 1395, 8474),
                           (2200, 1, 6, 2302, 2979),
                           (4096, 0, 4, 6583, 6636)]:
        for extra in (1, 0):
            x = peak = B
            for j in reversed(range(3**a)):
                x = max(H, G[x]+c-extra-s[j])
                peak = max(peak, x)
            assert peak <= U and (extra == 0 or x <= B)
            print("reverse", H, c, a, B, extra, x, peak)


def forward():
    for H, a, U in [(48, 6, 93), (512, 8, 768)]:
        x = peak = H
        for i in range(3**a):
            x = max(H, G[x]-s[i])
            peak = max(x, peak)
        assert x == H and peak <= U
        print("forward", H, a, x, peak)


def carry():
    slack = 100
    for k in range(5, 4096):
        R = peak = 0
        for j in reversed(range(2*k)):
            R = max(2*k-2, G[max(0, R-1)])-s[j]
            peak = max(R, peak)
        assert 0 < peak < 4*k
        U = 1+G[peak-1]-2*k
        if U > 0:
            V = 2+G[U-1]-2*k
            assert V <= -2, (k, peak, U, V)
            slack = min(slack, -2-V)
    print("carry 5..4095, minimum second-step slack", slack)


def small():
    cases = 0
    for k in range(1, 5):
        L = 3**k
        for d in (1, 2):
            C = d*L
            for u in range(1, min(L, 2*k)+1):
                for z in range(min((3-d)*L, 2*k+1)):
                    i, v = C-u, C+z
                    v += s[v]+1-s[i]
                    i += 1
                    if v >= i:
                        continue
                    cases += 1
                    while v < i:
                        assert 0 <= v < 3*L and i < C+2
                        v += s[v]+1-s[i]
                        i += 1
                    assert i <= C+2 < C+L and 0 <= v < 3*L
    print("small carries, losses", cases)


def cap():
    z = -1
    for j in range(N):
        # Uniform upper envelope, including injection from a negative input.
        upper = 21 if z < 0 else max(21, 1+G[z])
        z = min(j, upper-s[j])
    assert 4*z <= 3*N
    print("cap", N, z)


def base():
    states = set(range(-1094, 6637))
    for t in range(3**9, 6522, -1):
        cost = ternary(t-1)
        states = {x + (ternary(x) if x >= 0 else 2187-ternary(-1-x)) - cost
                  for x in states}
    assert states == {2068}
    print("base 2187, time 6522", states)


if __name__ == "__main__":
    for test in (reverse, forward, carry, small, cap, base):
        test()
    print("All finite checks passed.")
