"""Fixed rational estimates for SlowDigits. No phases or radices are generated."""
from fractions import Fraction as Q
from math import lcm

from verify_block_spectrum import root as root_up
from verify_crossing_potential import log_bounds
from verify_digit_profile import activation, first_hits

B = 2**20
L = 184
HALF = Q(1, 2)
GAIN = (1744, 1989, 2256)


def motion(i):
    """Bound the discounted square norm on i/20 <= |d(0)| <= (i+1)/20."""
    lo, hi = Q(i, 20), Q(i+1, 20)
    if hi <= HALF:
        a, b = -Q(".6"), Q(0)
    elif hi <= 1:
        a, b = -Q(".16"), Q(".33")
    else:
        a, b = Q(0), 1/(1+(lo+hi)/2)

    # P(v)=(a+b*v)*(v*v-1/4). Use v-grid interpolation for both P
    # and the expression with the derivative of P on a free arc.
    m, n = 32, 128
    affine, p = [], []
    for j in range(m+1):
        v = Q(j, m)-HALF
        f = (a+b*v)*(v*v-Q(1, 4))
        fp = 2*a*v+b*(3*v*v-Q(1, 4))
        p.append(f)
        affine.append((v*v+fp*v+max(-fp*hi, -fp*lo)-f, -2*v-fp))
    p0 = max(p)+(2*abs(a)+3*abs(b))/(8*m*m)
    error = (2*abs(1+a)+6*abs(b)*(2+hi))/(8*m*m)
    # Convexity in the clock coordinate gives the maximum at an end.
    # Use a common integer denominator for the sampled affine functions.
    den = lcm(*(x.denominator for pair in affine for x in pair))
    lines = [(int(x*den), int(y*den)) for x, y in affine]
    rim = []
    for j in range(n+1):
        u = Q(j, n)-HALF
        rim.append(u*u+error+Q(max(n*x+(j-n//2)*y for x, y in lines), n*den))
    step = []
    for j in range(n):
        value = max(rim[j], rim[j+1], 0)
        # The stationary alternative v=u+d0 can occur here.
        if Q(j, n)+lo <= 1:
            value = max(value, hi**2)
        step.append(value)
    mean = sum(step)/n
    var = sum((x-mean)**2 for x in step)/n
    folded = mean+root_up(var/12)
    # d changes at rate <= rho+sigma*|d-d0|, even at integer waits.
    rho = (6+3*hi)/L+Q(".000006")
    sigma = Q(3, L)
    loss = (2+abs(a)+abs(b)/2)*rho/(1-sigma)
    loss += 2*rho*rho/((1-sigma)*(1-2*sigma))
    return root_up(folded+p0+loss)+Q(6, B)


def variance():
    maximum, index = max((motion(i), i) for i in range(72))
    assert maximum < Q(".804")
    print("Discounted norm in millionths, upper bound", -(-maximum*10**6//1),
          "on twentieth", index)


def second_return():
    # Bounds on the affine rotation itself.
    p, q = Q(".08197"), Q(".08198")
    assert log_bounds(1+1/(p+HALF))[0] > 1
    assert log_bounds(1+1/(q+HALF))[1] < 1
    d_lo, d_hi = (x+HALF-log_bounds(1+x+HALF)[i] for x, i in ((p, 1), (q, 0)))
    assert d_hi < Q(".124")
    assert p+1-d_hi > Q(".958") and q+1-d_lo < Q(".959")
    growth = 1+1/(q+HALF)
    for k, s in [(4, Q(".045")), (7, Q(".010"))]:
        assert (growth**k-1)*s > 1
        assert growth**(k-1)*(1+p+HALF)*s > 1+s-d_lo
    assert p-Q(".045") > Q(".035") and Q(".959")+Q(".045") < Q("1.028")
    assert Q(".959")+Q(".010") < Q(".97")

    # The two inverse-time tests and the separate final descent.
    step, gap = Q(1, 2000), Q(7, 4*B)
    assert Q(".028")-gap > -Q(".05")
    assert 1/(HALF+Q(".028")-gap) < Q("1.91")
    assert 1/(1+Q(".535")) > Q(".65")
    assert Q(".028")+120*step-gap > q and Q(".035")+1-160*step < Q(".958")
    charge = (step+gap)*Q("1.26")+gap*(120*Q("1.91")+161)
    assert charge < Q(8, 15)*min(Q(".031400")-Q(".028"), Q(".035")-Q(".031408"))
    descent = step*Q(".35")+161*gap+Q(1, B)
    assert Q(".0163")-(Q(".031408")-Q(".028"))-descent > Q(".012")
    print("Second return inverse-time error below", -(-charge*10**6//1), "millionths")


def iterate(x, table):
    prev, total = Q(0), Q(0)
    for end, speed in table:
        total += max(0, min(x, end)-prev)/(1+speed)
        prev = end
    return total-Q(100, B)


def profiles():
    # InverseSeams (1) with the affine field.
    for n, z in ((2, Q(".125")), (1, Q(".55"))):
        bound = 2**(n-1)*z+(2**(n-1)-1)*Q(".124")
        assert bound < log_bounds(1+(1+z-Q(".124"))/Q("1.582"))[0]
    one = ((Q(".125"), HALF), (Q(".55"), 1), (1, Q("1.5")))
    two = ((Q(".023"), Q(1, 3)), (Q(".12"), HALF), (Q(".33"), 1), (1, Q("1.6")))
    x = 1
    for bound in [Q(".33"), Q(".12"), Q(".023")]:
        x = iterate(x, one)
        assert x > Q(".124")+bound
    x = 1
    for _ in range(3):
        x = iterate(x, two)
    eps = Q(25, B)
    assert Q(".023")/4+eps < Q(".006")
    assert x > Q(".023")+Q(".006")
    assert Q(".023")/16 < Q(".0015")
    assert 2*eps+Q(".0015") < Q(".00155")
    assert Q(".035")+1-HALF+1 < Q("1.6")
    for j, u in enumerate(GAIN):
        bound = B << j
        levels = first_hits(bound, 3, depth=15+j, parts=32,
                            initial_gain=lambda x, h: h*x//(2*h+x))
        for row, cap in zip(levels, (68, 405, u), strict=True):
            need, s, n = activation(bound, row, 1)
            assert Q(need, bound)+Q(2, bound-1) < Q(cap, bound)
            assert s > 0 and n < bound//500
        assert Q(".012")-Q(405+2*u+50, bound) > Q(".008")
    print("Return and launch counts passed")

def transfer():
    gamma = sum(Q(1, B**j) for j in range(4))
    assert (gamma-1)*(1+Q("4.6")) < Q(".000006")
    assert Q(6, B) > (gamma-1)*Q("4.6")
    assert (gamma-1)*2*L*B < 369
    # At the translated profile and throughout the signed comparison.
    pad = (gamma-1)*4*L+Q(L, B**3)
    assert Q(".035")+3+pad < Q("3.07")
    assert -1-2-pad > Q("-3.1")
    assert Q(".008")-Q(20, B) > 0
    assert -3-pad > Q("-3.1")
    assert gamma*Q("4.57") < Q("4.571")
    assert Q("4.571")+Q(".020")+HALF+Q(8, B) < Q("5.1")
    h = Q(1, 6*1024)
    endpoint = h/3+Q("5.1")*h*h
    assert 2*Q(".020")+endpoint+Q(19, B) < Q(".05")
    assert 6+9 < 18
    assert Q(25+380-369-19) > 10*gamma+Q(".05")*B/(B-1)
    assert Q("4.6")+Q(".020")+Q("5.1")*h+HALF+1 < 8
    # Lower path used after the initial delay.
    assert Q(".00155")+Q(20, B)+Q(L, B**3) < Q(".002")
    assert Q(".008")+Q(".99")-Q(14*L)*(gamma-1) > Q(".97")
    assert Q(100*L, B**2) < 1 and 100*L > 7*(12*L+1)
    assert Q(L, B**3) < Q(".001")
    assert Q(20, B)*B**3 > 12*L
    assert 12*L-L-Q(".05") > 10*L
    # Width and speed margins in BandEntrance (1).
    assert 405+2*max(GAIN)+122 < Q(".008")*B
    assert Q(".035")+Q(".02")+Q(20, B) < Q(".179")
    print("Slow-clock shifts and integer tolerances passed.")


def check():
    variance()
    second_return()
    profiles()
    transfer()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
