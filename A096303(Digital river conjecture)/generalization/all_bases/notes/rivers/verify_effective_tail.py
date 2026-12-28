"""Checks for EffectiveTail; the very large powers are never materialized."""
from collections import Counter
from fractions import Fraction as Q
from random import Random


def digit_sum(x, b):
    assert x >= 0
    s = 0
    while x:
        x, u = divmod(x, b)
        s += u
    return s


def carry(b, rng, counts):
    D = b-1
    h = rng.randint(3, 12)
    k = rng.randint(h, h+10)
    delta = rng.randint(-b, b)
    V = b**k
    B = b**h
    z = rng.randint(1, b*b)
    if z % b == 0:
        z -= 1
    C = z*V
    u = rng.randrange(V)
    w = rng.randrange(V)
    i, x = C-1-u, C-1-w
    xp = x+digit_sum(x, b)+1-delta-digit_sum(i, b)
    assert C-1-xp == w+digit_sum(w, b)+delta-1-digit_sum(u, b)
    assert (w-u+delta+x-i-delta) % D == 0
    counts["descending"] += 1
    j = rng.randrange(B)
    for y in (0, -1, -B, B-1, rng.randrange(-B, B)):
        sd = digit_sum(y % B, b)+y//B
        lhs = digit_sum(C+y, b)-digit_sum(C+j, b)
        assert lhs == sd-digit_sum(j, b)+D*(k-h)*(y < 0)
        counts["signed"] += 1
    M = B//b
    J = rng.randrange(1, b)
    w = rng.randrange(J*M)
    u = rng.randrange(M)
    j = M-1-u
    Y = J*M-1-w
    c = rng.randint(-2*b, 2*b)
    wp = w+digit_sum(w, b)+c-digit_sum(u, b)
    assert J*M-1-wp == Y+digit_sum(Y, b)+1-(J+c)-digit_sum(j, b)
    assert (Y-j-(J+c) + w-u+c+1) % D == 0
    counts["reflected"] += 1


def allocation(p):
    h, a = 2*p-8, 2*p+7
    l = (h-1).bit_length()
    eps = Q(1, 2**a)
    tau = Q(1, 2**(a+l+5))
    G, Gs = eps**2/2**(h+22), eps/2**(h+16)
    assert (5*h+4)*tau < Q(3, 16)*eps
    assert -Q(7, 8)*eps+(5*h+2)*tau < -eps/2
    assert -Q(7, 8)*eps+(5*h+2)*tau+eps/8 < -eps/64
    assert Q(1, 1)*eps-eps/8-(5*h+2)*tau > eps/2
    assert Gs*eps == 64*G
    assert eps**2/(32768*2**h) >= 4*G
    assert (eps/16)*(3*eps)/(8192*2**h) >= 4*G
    assert G/8 < tau/2
    # E_2 allowance plus the endpoint adjustment in a protective strip.
    assert 4*eps/2**(h+12) < eps/2**(h+6)
    assert 1+4/G < 64/G
    assert 2**(p-1) >= 3*(2*a+h+25)


def higher_orders():
    # Check the two common lower endpoints, then use the derivative bounds.
    assert 2*(1000+5) < 10**(1000//100)
    assert Q(1, 1000) < Q(1, 100)
    assert 2**7 >= 100 and 7+20 < Q(100, 3)
    for h in (10, 12, 20, 40, 200):
        for v in (100*h+1, 101*h, 1000*h+1):
            u = h+2+Q(v, 100)
            assert v//2 >= 2*(u+2)+6
            assert v-2-Q(v, 100) >= 6*u+4


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng, counts = Random(815), Counter()
    for b in (4, 9, 13, 127, 128, 257, 2027):
        for _ in range(200):
            carry(b, rng, counts)
    for p in range(9, 101):
        allocation(p)
    higher_orders()
    print(dict(counts), "and scale margins")
