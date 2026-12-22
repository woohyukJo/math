"""Optional regression tests for DigitalRiversOneAboveAPowerOfTwo. No result is a proof input."""
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O")


def digits(b, n):
    assert n >= 0
    ans = 0
    while n:
        n, r = divmod(n, b)
        ans += r
    return ans


def transitions(b):
    """Check the grouped lower bounds by digit pairs, without iterating rivers."""
    d = b - 1
    m, b3 = b*b, b**3
    p = d//4 + 6
    length = 2*b+5
    delta = (d*(p-1)+1)*(m+2*b)
    g = {}
    for l in range(-2*d, d//2-1):
        g[l] = sum(d-1-d*((l+i+j)//d) for i, j in product(range(b), repeat=2))
        J = d//2 - 2 - l
        assert 2*g[l] >= (m-1)*(2*J+1)-2
    assert max(w+digits(b, w) for w in range(length))-(d-4) < length
    if b == 17:
        floor = -length
        for q, expected in zip((3, 2, 1, 0), (3989, 11658, 22348, 48641)):
            for e in reversed(range(b)):
                a, z0 = divmod(floor + length, b3)
                z = z0-length
                prefix = max(0, z//m)
                j = 6-q-e+a
                if j+prefix < 0:
                    floor = a*b3-length
                else:
                    gain = 143+288*(j+prefix)
                    assert gain <= g[q+e-a-prefix]
                    floor = min((a+1)*b3-length, floor+gain)
            assert floor == expected
        assert max(w+digits(b, w) for w in range(25)) == 32
    else:
        floor = -length
        for q, last, nxt in ((3,0,2), (2,2,5), (1,5,10), (0,10,14)):
            a = last*d//32
            n = d//2-1-q+a
            assert 1 <= n <= b
            actual = sum(g[q+e-a] for e in range(n))
            assert 2*actual >= (m-1)*n*n-2*n >= d*d*n*n
            floor = nxt*d//32*b3-length
            assert 2*(floor-(a*b3-length)) <= d*d*n*n
    assert floor >= delta
    print(f"b={b} grouped lower bound {floor} >= {delta}")


def seed(b):
    """Independently enumerate the initial signed states at the first word."""
    d = b-1
    k = d//4+3
    K = d*k-1
    H = (2*k+2)*d
    assert max(x+digits(b, x) for x in range(H+1)) <= H+2*d-4
    assert 3+2*d*k+max(digits(b, x) for x in range(d*k+1)) <= H
    xs = {x for x in range(-3*d-3, b*b+13*d+1) if (x+1) % d == 0}
    for t in range(b**3, d*b*b, -1):
        assert all((x-t+2) % d == 0 for x in xs)
        if t == (d*b+1)*b:
            assert min(xs) >= -3*d and max(xs) <= K+d
        xs = {x+(digits(b, x) if x >= 0 else K-digits(b, -1-x))-digits(b, t-1)
              for x in xs}
    assert xs == {d*(k-3)-2}
    print(f"b={b} initial word at {d*b*b} gives {min(xs)}")


def small_envelopes(b):
    """Check the forward and reverse ceilings independently in the first radices."""
    d = b-1
    p = d//4 + 6
    m, b3 = b*b, b**3
    H = (d//2+8)*d
    s = bytearray(b**4+1)
    for i in range(1, len(s)):
        s[i] = s[i//b]+i % b
    maxf = [0]*(2*b3+1)
    for x in range(len(maxf)):
        maxf[x] = max(x+s[x], maxf[x-d] if x>=d else 0)

    for start, entry, bias, lag in ((0,H,0,False), (0,H,1,True),
                                     (m+2*b,d*p,1,False)):
        upper = entry
        for t in range(start,b**4):
            x = upper - (upper-t-1+bias)%d
            if lag:
                x = min(x,t-d)
            upper = max(entry, maxf[x]+bias-s[t]) if x>=0 else entry
            assert upper <= b3+m+b
        assert upper <= H

    for c in range(-1, 2):
        upper = m
        ceiling = m + (2 if c == -1 else 13)*d
        for i in reversed(range(b**4)):
            x = upper - (upper-i+c+1)%d
            upper = max(m, maxf[x]+c-s[i])
            assert upper <= ceiling
    print(f"b={b} forward and reverse envelopes through {b**4} OK")


if __name__ == "__main__":
    for radix in (17,33,65,129):
        transitions(radix)
        seed(radix)
        if radix <= 33:
            small_envelopes(radix)
