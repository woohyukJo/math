"""Integral descent and a restricted cost interval for CentralCosts."""
from bisect import bisect_left
from fractions import Fraction as Q
from verify_eight_rotations import scale_grid, minorant, S
from verify_velocity_bounds import positive_counts, drop_counts, S as T


def descent(w, depth, cap_order, extra=Q(1, 500), *,
            contraction=Q(1, 2), initial=Q(13, 6)):
    # Each caller proves its own contraction and bound 1+M(x) <= initial+x.
    def initial_ratio(x):
        return initial.denominator*S, initial.numerator*S+initial.denominator*x

    grid = scale_grid()
    numer = [initial_ratio(x)[0] for x in grid]
    denom = [initial_ratio(x)[1] for x in grid]
    bounds, cap = [w], None
    for j in range(1, depth):
        low = minorant(grid, numer, denom)
        floor = low(w)
        new = min(-(-w*contraction//1), w-floor)
        z, count = S, 0
        # low uses the old cell table, kept unchanged throughout this loop.
        ns, ds = numer.copy(), denom.copy()
        for i in range(len(grid)-1, 0, -1):
            while low(z) > floor+2048+grid[i] and count < 100000:
                z = low(z)
                count += 1
            ns[i], ds[i] = initial_ratio(grid[i])
            if count*ds[i] > (count+1)*ns[i]:
                ns[i], ds[i] = count, count+1
        numer, denom = ns, ds
        bounds.append(new)
        if j+1 == cap_order:
            i = bisect_left(grid, new-(-S*extra//1))
            cap = Q(denom[i]-numer[i], numer[i])
        w = new
    return bounds, cap


def directed(n=24, T0=10**8):
    bound = 3*n
    rates = [max(0, T0*(i-n)//n) for i in range(bound+1)]
    values = [None, Q(rates[15*n//8], T0)]
    for j in range(2, 5):
        out = [0]*(bound+1)
        for i in range(7*n//6, bound+1):
            worst = 0
            for start in range(n):
                w, count = 0, 0
                while w < n*T0 and count < 80*n:
                    arg = i-n+(start+count) % n+w//T0
                    w += rates[min(bound, arg)]
                    count += 1
                worst = max(worst, count+1)
                if worst > 80*n:
                    break
            out[i] = max(out[i-1], sum(rates[i-n:i])//n,
                         T0*(2*i-n*(j+1))//(2*n))
            if worst <= 80*n:
                out[i] = max(out[i], T0*n//worst)
        rates = out
        values.append(Q(out[15*n//8], T0))
    return values


def certificate():
    w32, _ = descent(S//32, 5, 3)
    w16, M3 = descent(S//16, 5, 3)
    w, M4 = descent((13*S+71)//72, 6, 4)
    assert w32[4]*150000 < S and w16[4]*25000 < S and w[5]*30000 < S
    assert M3 <= Q(1, 6) and M4 <= Q(1, 7)
    upper = directed()
    assert upper[3] > Q(3, 8) and upper[4] > Q(1, 4)
    rates = positive_counts()
    drops = drop_counts(rates, h=4, depth=40, extra=upper)
    assert drops[0][30] <= 110 and drops[1][30] <= 1800
    assert drops[2][30] <= 28000 and drops[3][8] <= 300000
    assert rates[2][25]*5000 >= T and rates[3][24]*25000 >= T
    return rates, drops


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rate, drop = certificate()
    print("regular directed speeds", directed()[1:])
    print("near-front reciprocal speeds",
          [[T//s[i]+1 for i in (18, 19, 23, 24, 25, 26)] for s in rate[:5]])
    print("global reciprocal drops",
          [[s[i] for i in (8, 20, 22, 24, 26, 28, 30)] for s in drop])
