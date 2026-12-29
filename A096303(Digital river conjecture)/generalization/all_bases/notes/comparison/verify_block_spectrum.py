"""Integer and rational checks for the block estimate in BlockSpectrum."""
from fractions import Fraction as Q
from math import isqrt
from functools import cache
from itertools import product
from random import Random

from verify_frequency_grid import PI, SQ, squared
from verify_seam_variation import branch_bounds, mass
from verify_crossing_potential import log_bounds

K, N = 104, 4096
B = 2**24
S = 2**32
M = 12300
ROWS = (
    # radix lower bound, P lower and upper, mean error, reciprocal slope, charge
    (B, Q(1), Q("1.501"), Q(".000001"), Q("1.001"), Q(36)),
    (2*B, Q(2), Q("3.01"), Q(".006"), Q("1.25"), Q("52.2")),
)


def rounded(x):
    return Q(-(-S*x//1), S)


def root(x):
    return Q(isqrt(x*S*S//1)+1, S)


def logarithm(x):
    assert x >= 1
    n = (x.numerator//x.denominator).bit_length()-1
    u = (x-2**n)/(x+2**n)
    return rounded(n*Q(".693148")+2*u+2*u**3/(3*(1-u*u)))


@cache
def estimates(k):
    # h is rounded down in the outer estimates.
    a = Q(squared(k, K, 84), SQ*k)/PI
    h = Q(9*isqrt(k*S*S), 2*S)
    u = h+2*k
    value = logarithm(1+(M+6*k)/h)+logarithm(1+(M+6*k)/u)+1
    return a, rounded(1/h+1/u), rounded(1/h**2+1/u**2), value


def blocks(low, high, delta, inv):
    charge = Q(0)
    variation = Q("12.1")+Q("9.8")*(inv-1)
    for k in range(1, N+1):
        a, s, sq, e = estimates(k)
        length = 2*((1+delta)*k+Q(9, 2)*root(k))
        j = root(1+length/low)/4
        vals = []
        for g in (1, k//(k & -k)):
            rate = root(high*(length+high*g))
            other = j+(e+high*g*s)/PI+variation*k*(s+high*g*sq)/(2*PI)
            vals.append(inv*rate+other*root(Q(1, g)))
        charge += rounded(a*max(vals))
    return charge


def density():
    # Complete units by inclusion-exclusion, followed by the centered coset bound.
    tau = Q(44, 7)*K
    assert Q(3, 2)*B/(B-1) < ROWS[0][2]
    assert Q(2, 1)*ROWS[0][2]/B < ROWS[0][3]
    assert 2*tau*ROWS[0][2]/B < 1-1/ROWS[0][4]
    base, _, p, d, inv, _ = ROWS[1]
    assert 1/(170*PI)+p*mass(170)/isqrt(base) < d
    prod2 = (1+root(Q(1, 3)))*(1+root(Q(1, 5)))
    prod1 = 1+root(Q(1, 3))
    loss = p*Q(22, 7)*K/isqrt(base)*max(prod2/2, Q(2, 3)*prod1)
    assert loss+4*tau*p/base < 1-1/inv


def tail():
    assert N == 64**2 and M == 12300
    p = max(row[2] for row in ROWS)
    assert 2*(Q("1.006")+Q("4.5")/64) < Q("2.16")
    assert root(p*(Q("2.16")+p)) < 4
    assert root(Q("2.16")+Q(1, N))/4 < Q(".37")
    assert (1+p/Q("4.5"))/(PI*Q("4.5")) < Q(".12")
    assert (Q(M, N)+6)/Q("4.5") < Q("2.01")
    assert logarithm(1+Q("2.01")*64) < 64*Q(".077")
    assert ((2*p/Q("4.5")+1)/64+2*Q(".077"))/PI < Q(".07")
    assert 4*Q("1.25")+Q(".37")+15*Q(".12")+Q(".07") < 15


def energy():
    # A finite illustration of the folded norm with exact Gaussian-integer data.
    rng = Random(563)
    for n in range(1, 80):
        for size in (1, 2, n//2+1, n, n+1, 2*n-1, 4*n+n//4):
            q, r = divmod(size, n)
            re, im = [0]*n, [0]*n
            for i in range(size):
                a, b = rng.choice(((3, 4), (4, -3), (-3, -4), (-4, 3)))
                re[i % n] += a
                im[i % n] += b
            norm = sum(x*x+y*y for x, y in zip(re, im))
            upper = 25*(q*q*n+(2*q+1)*r)
            assert norm <= upper and 16*n*upper <= 25*(4*size+n)**2
    for r, n in product(range(1, 50), range(1, 100)):
        assert (4*r-n)**2 == (4*r+n)**2-16*r*n
        if 4*r == n:
            assert (4*r+n)**2 == 16*r*n


def scalar():
    assert K == 104 and 2*B == 2**25
    assert log_bounds(Q(2))[1] < Q(".693148")
    # Both the sampled time coefficients and the regular multiplier remainder.
    n = isqrt(B)//3
    assert n >= 1365 and Q(3*8192*(n+1), 2*n) <= M
    assert Q(1, 9)+Q(6, 36*isqrt(B))+Q(220, isqrt(B))+Q("3.48")/n < Q(".18")
    assert Q(128**2*4*K*K, isqrt(B)**3)/PI+Q(12, isqrt(B)) < Q(".01")
    assert Q(10*2*K, B) < Q(".002")
    assert Q(1, 2)+Q(6, 128) < Q(".55")
    assert Q(2*K*K, 3*N*isqrt(N))/PI*15 < Q(".14")
    assert Q(1, K)/PI < Q(".0031")
    for base, low, high, delta, inv, cap in ROWS:
        rows = [branch_bounds(Q(i, 100), Q(i+1, 100), delta)
                for i in range(-427, 427)]
        assert all(v+j <= Q("9.8") and v+2*j+e <= Q("12.1")
                   for v, e, j in rows)
        z = blocks(low, high, delta, inv)
        actual = z+Q(6, 3)+Q(".18") + Q(".14")+inv*Q(".01")+Q(15)*Q(".002")
        print("P upper, block sum, total upper bound in millionths",
              high, -(-z*10**6//1), -(-actual*10**6//1))
        assert actual < cap
        assert cap/isqrt(base)+Q(250, base) < Q(".01")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    density()
    tail()
    energy()
    scalar()
