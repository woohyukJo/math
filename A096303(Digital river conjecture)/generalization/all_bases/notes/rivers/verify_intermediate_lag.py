"""Finite identities underlying IntermediateLag, with no density claims."""

from collections import Counter
from random import Random

from verify_single_drift import digits as s


def assignments(b, slopes, target, rng, counts):
    a = 1
    while b**a <= 2*max(slopes)+2:
        a += 1
    width = a+2
    # Each of the two fields starts after a zero buffer of length a.
    step = 2*width
    v = (1+b**step)*b**width
    lo = (b**a-target-1)*b**width
    hi = (b**(a+1)-target-1)*b**(step+width)
    x = lo+b**width+hi
    y = lo+hi+b**(step+width)
    assert (x-y) % (b-1) == 0
    for c in slopes:
        carry = rng.randrange(c+1)
        first, second = x+c*v+carry, y+c*v+carry
        assert max(first,second) < b**(2*step)
        assert s(b, first)-s(b, second) == (b-1)*(c == target)
        counts["buffered field comparisons"] += 1


def check_slopes(b, q, k, r, rng, counts):
    a = [k*i for i in range(r)] + [k*r+j*q for j in range(k)]
    p = [k*i for i in range(r+q)]
    end = k*(r+q)
    future = [end+j*q for j in range(3)]
    assert p[-1] not in a and k*r+k*q == end
    assert not set(a+p).intersection(future)
    slopes = sorted(set(a+p+future))
    for target in [p[-1]]+future:
        assignments(b,slopes,target,rng,counts)
    counts["distinct slopes"] += 1


def simulate(b, rng, stats):
    D = b-1
    m = D//(D & -D)
    h = 4
    H, P = D*h, b**h
    e = 1
    C = 1
    for _ in range(30):
        tau1 = rng.randrange(1,4)
        q = rng.randrange(2,6)
        tau2 = tau1+q
        k = rng.randrange(1,q)
        d = D+(2-C) % D
        theta,rem = divmod(P-H-C+1-d,D)
        assert not rem and theta > 0
        # Truncate only the length of the prefix for the direct high-digit
        # check. Row identities are independent of theta.
        prefix = (b**(d-e)-1)//D
        assert s(b,prefix-1)+e+theta*D == P-H-C
        x = []
        for tau in (tau1,tau2):
            w = rng.randrange(2)
            chi = (pow(2,tau,D)*(1-C-tau-w)) % D
            y = H-1-C-w-s(b,w)-s(b,tau)
            local = P*P-tau*P-1-w
            assert local+s(b,local)+P-H-C == P*P-(tau-1)*P+y
            for j in range(tau-1,0,-1):
                if y < 0:
                    break
                local = P*P-j*P+y
                z = y+s(b,y)-C-s(b,j-1)
                assert local+s(b,local)+P-H-C == P*P-(j-1)*P+z
                y = z
            assert y >= 0 and (y+d) % D == chi
            x.append(y)
            stats["physical arrivals"] += 1
        left, right = x
        condition = (pow(2,k,m)*(left+d)-right-d) % m == 0
        for _ in range(k):
            left += s(b,left)+d
        assert ((left-right) % m == 0) == condition
        stats["lag conditions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    generator = Random(50)
    counts = Counter()
    for base in range(2,20):
        for difference in range(2,9):
            for lag in range(1,difference):
                for start in (0, 1, 4):
                    check_slopes(base,difference,lag,start,generator,counts)
        if base >= 6:
            simulate(base,generator,counts)
    print(dict(counts))
