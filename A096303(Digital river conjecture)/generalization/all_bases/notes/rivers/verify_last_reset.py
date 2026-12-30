"""Arithmetic for LastReset, VariableHeights and FastPlacement.

No full-size physical orbit or asymptotic entrance assumption is tested.
"""
from fractions import Fraction as F
from random import Random

from verify_early_release import digits
from verify_short_release import exp_bounds


def constants():
    margin = F(959, 1000)
    e = F(1, 128)
    assert F(1042, 1000)*(F(25+60, 100)+8*e) < 1
    assert margin*(1-10*e)-2*e > F(85, 100)
    assert margin*(F(70, 100)-14*e)-2*e > F(54, 100)
    assert margin*(F(93, 100)-10*e)-2*e > F(78, 100)
    assert F(60+2, 100)+9*e < F(78, 100)
    assert F(2, 100)+e < F(3, 100)
    c = F(47, 10)
    den = 1-1/exp_bounds(c)[0]
    assert den/(e*c) > exp_bounds(c*F(60, 100))[1]
    upper = (c*e+1/exp_bounds(c*(F(54, 100)-7*e))[0])/den
    lower = 1-1/exp_bounds(c*(F(7, 100)-e))[0]
    assert upper < lower
    for b, rho in ((128, F(285, 1000)), (640, F(30, 100))):
        assert margin*((1-rho)*b-8) > F(60, 100)*b+3
    # Weight, inner placement, and the two physical observation times.
    assert 128*(1-1/exp_bounds(F(5))[0])/5 > exp_bounds(F(3))[1]
    assert exp_bounds(5*F(139, 1000))[0] > 2
    assert F(79, 100)**3 < F(1, 2)
    assert sum(F(79, 100)**i for i in range(11)) > 4
    assert F(139, 1000)+e < F(15, 100)
    assert F(19, 100)+e < F(20, 100)
    assert F(90-20-60, 100) > 2*e
    assert margin*(F(1, 10)-3*e) > 3*e+(1-margin)*F(139, 1000)


def nested_chart(b, rng):
    s = lambda x: digits(b, x)
    D = b-1
    g = rng.randrange(6, b//2+4)
    d = rng.randint(0, 3*b//5-4)
    A = g-d+1-D
    l = rng.randint(4, 8)
    H = b**l
    k = b-9
    h = (D*l+k+k*H-H*15//1000)//D
    L = D*l+k+k*H-D*h
    assert H <= 100*L <= 2*H
    # v has units digit three and the required sum. Evaluate high clocks
    # by complementation, without materializing a word of h digits.
    q, rem = divmod(k+3+d, D)
    v = 3+b*rem+b*b*(b**q-1)
    assert s(v) == g+7+k-A-D
    for j in range(4):
        cost = D*(h-1-l)-s(v-j)
        a = D*h-D*l-k+A-cost
        assert a == g+7-j
        i = rng.randrange(H)
        for u in (rng.randrange(k*H), k*H+rng.randrange(D*l)):
            z = u-k*H
            digit = s(z) if z >= 0 else D*h-1-s(-1-z)
            old = k*H+z+digit+A-cost-s(i)
            new = u+s(u)+a-s(i) if z < 0 else z+s(z)+a+L-s(i)
            assert old == new
            assert (u-i+a-1-(z-cost-i+A-1)) % D == 0


def last_word(b, rng):
    D = b-1
    s = lambda x: digits(b, x)
    h = rng.randint(5, 12)
    M, B = b**h, b**(h-1)
    k = b-4
    Y = k*M
    g = rng.randrange(6, b//2+4)
    A = g-rng.randint(6, 3*b//5-1)
    end = g-A-4
    assert 0 <= end <= 3*b//5-4
    L = M-5*B//10
    L += (2*k-L) % D
    r, rem = divmod(D*h+k+Y-L, D)
    assert not rem
    for d in (-2, -1, 0, rng.randint(0, end), end):
        v = end-d
        assert 0 <= v < D
        cost = D*(r-h-1)-v
        a = g-d
        assert D*r-D*h-k+1+A-cost == a
        assert a+d == g and a+b-2-(k-d+2) == g
        for i in (0, rng.randint(1, M-1), M-1):
            for w in (rng.randrange(Y), Y+rng.randrange(D*h)):
                z = w-Y
                if z < 0:
                    source = Y+z+D*r+A-s(-1-z)-cost-s(i)
                    target = w+s(w)+a-s(i)
                else:
                    old_cost = cost-1+D*h if i == 0 else cost+s(i-1)
                    source = Y+z+s(z)+A-old_cost
                    target = z+s(z)+a+L-(D*h if i == 0 else 1+s(i-1))
                assert source == target
                assert (w-i+a-1-(z-cost-i+A)) % D == 0
                assert (target-i-1+a-1-2*(w-i+a-1)) % D == 0
        i = rng.randrange(B)
        z = rng.randint(-M, M-1)
        sig = s(z) if z >= 0 else D*h-1-s(-1-z)
        assert s(M+z)+a-s(M-B+i) == sig+a+1-D-s(i)
    W = rng.randrange(M-B//20, Y)
    off = W+s(W)-D*h-k-Y+A
    for r1 in (r, r+B//(10*D)):
        L1 = D*h+k+Y-D*r1
        assert 10*M-8*B <= 10*L1 <= 10*M-3*B
        last = W-Y+D*r1+A-s(Y-1-W)-1
        assert last == W+s(W)-L1+A == D*r1+off
        assert B < 5*last and last < b*M


def placement(b, rng):
    D = b-1
    s = lambda x: digits(b, x)
    n = rng.randint(4, 9)
    S = b**n
    d = rng.randint(5, 2*b)
    C = 2-d
    d1 = d+12*D
    theta, rem = divmod(S-D*n-C+1-d1, D)
    assert not rem
    # U2 consists of a high leading block, zeros and a fixed low block.
    leading = (b-5)*b*b+b//2
    q, low = divmod(d1-d-s(leading)-1, D)
    U2 = leading*b**(q+4)+1+b*low+b*b*(b**q-1)
    assert U2 % b == 1 and s(U2) == d1-d
    before = d+s(U2-1)+D*theta-3
    assert before == S-D*n-C-3
    i = rng.randrange(16*S//100, 18*S//100)
    x = rng.randrange(2*S//100, 4*S//100)
    tau = rng.randint(1, 12)
    w = rng.randint(0, 3*b)
    y = i*S+x-1-C-w-s(w)-s(tau)
    for j in range(tau-1, 0, -1):
        assert 0 <= y < S*S
        y += before-d+s(y)-C-s(j-1)
    assert y//S == i+tau-1 and S <= 100*(y % S) <= 5*S
    t = (y//S+S//b-1)//(S//b)
    assert 5*t <= b


def fast_placement(b, rng):
    """FastPlacement (3)-(8) on example offsets in separated coordinates."""
    D = b-1
    s = lambda x: digits(b, x)
    n = rng.randint(6, 10)
    S, Q = b**n, b**(n-1)
    d = rng.randint(5, 2*b)
    C = 2-d
    A = 3*D//4+4
    d0 = 2-A+14*D
    theta, rem = divmod(S-D*n-A-D+1-d0, D)
    assert not rem and theta > 0
    leading = (b-5)*b*b+b//2
    q, low = divmod(d0-d-s(leading)-1, D)
    prefix = leading*b**(q+4)+1+b*low+b*b*(b**q-1)
    assert prefix%b == 1 and s(prefix) == d0-d
    before = d+s(prefix-1)+D*theta
    assert before == S-D*n-A-D
    assert s(S*S-S*Q) == D
    # Test the two prefix identities without constructing b**theta.
    cell = S-D*n-A
    beta = 40*b  # reciprocal window scale, for the digit identities alone
    i = rng.randint(2*S//beta+1, 3*S//beta-1)
    x = rng.randint(3*S//beta+D+1, 4*S//beta)
    x -= (cell-d+i*S+x)%D  # Z has residue cell-d modulo D
    assert 3*S <= beta*x <= 4*S
    tau = rng.randint(1, 24)
    w = rng.randint(0, S//(16*b*beta))
    y = i*S+x-1-C-w-s(w)-s(tau)
    for j in range(tau-1, 0, -1):
        assert 0 <= y < S*Q
        assert before+s(S*S-S*Q+y) == cell+s(y)
        y += cell-d+s(y)-C-s(j-1)
    assert y//S == i+tau-1 and 2*S <= beta*(y%S) <= 5*S
    assert (y+cell-pow(2, tau, D)*(1-C-tau-w))%D == 0
    u = rng.randint(1, 50)
    assert tau+Q+1-y//S-u == Q+2-i-u


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    constants()
    rng = Random(535)
    for b in (128, 129, 131, 191, 256, 639, 640, 1024, 4096, 10**9+7):
        for _ in range(150):
            nested_chart(b, rng)
            last_word(b, rng)
            placement(b, rng)
            fast_placement(b, rng)
    print("Rational bounds and 1500 sets of nested charts and placements passed.")
