"""Arithmetic checks for RotationRate, independent of any sampled cycle."""
from fractions import Fraction as Q
from math import ceil, factorial
from random import Random


def exp_lower(x, n=9):
    assert x >= 0
    return sum(x**i / factorial(i) for i in range(n + 1))


def check_weights():
    # For lambda in [0,4], the normalizing integral is at least 1/5.
    assert exp_lower(Q(4)) > 5
    for l in (Q(1, 1000), Q(2, 3), Q(1), Q(3, 2), Q(7), Q(123456)):
        tau = min(l, Q(1))
        assert (l+2)*tau/5 <= l*Q(3, 5)
    assert Q(2, 5)*Q(1, 100)**2/2 >= Q(1, 10**5)
    R = 10**12
    a, k, tau = Q(1, 10**9), Q(1, 10**22), Q(1, 10**9)
    assert 0 < a-2*k*(R+1) < a+3*k < 4
    assert a*R-k*R**2 >= 899 and exp_lower(Q(899)) > 2*R+2
    assert min(tau/(60*R), k*tau**2/10**5) >= Q(1, 10**45)
    assert exp_lower(Q(1000)) > 2*R
    assert (1+tau)/(1-2*a) < 1+Q(1, 10**8)
    # The second envelope has -1/2 < a_* <= 3/1000.
    assert 0 < 1-Q(12, 50) < 1+Q(2, 50) < 4
    assert 9-Q(12**2, 100) > 7 and exp_lower(Q(7)) > 12
    assert 11/(1-Q(101, 100)/10)**10 < 40
    assert (1-Q(101, 100)/10)**10 > 0


def check_periods():
    eps = Q(1, 10**8)
    cut = Q(54, 100)
    d = Q(1, 10**5)
    assert (1+eps)*Q(2, 3) < Q(68, 100)
    assert (1-cut)*d*Q(3, 1000) > eps
    assert exp_lower(Q(997, 1000)*Q(79, 100))*(1-cut) > 1
    assert cut/(1+eps)-Q(1, 2) > Q(39, 1000)
    assert exp_lower(Q(39, 1000))*Q(97, 100) > 1
    assert Q(3, 100)/3-eps > Q(9, 1000)
    assert 200*Q(9, 1000) > 1
    assert 79000+200+3 <= 81000
    assert 1+Q(81000, 1)/(1-Q(1, 1000)) < 82000


def check_insertion():
    rng = Random(246)
    for _ in range(3000):
        delta = Q(1, rng.randint(1000, 10**7))
        sigma = delta/2
        c = Q(rng.randint(1, 66666), 100000)
        w = min(Q(9, 10), c*(1+Q(rng.randint(1, 200), 100)))
        nu = sigma*c/w
        assert sigma/3 <= nu < sigma and c+nu < 1
        for t in (Q(0), nu/2, nu):
            y = -sigma+t*w/c
            assert c+t-y-2*delta < c
        D = Q(rng.randint(1, 10**8), 10**8)
        u = 1-c
        if w-c <= u*D/2:
            assert (1-c)*D-(w-c) >= sigma*u*D/4
        else:
            assert sigma-(1-D)*nu >= sigma*(w-c)/w > sigma*u*D/2


def check_counts(delta):
    J = 10**48
    N = ceil(10**62/delta**3)
    step = delta/J
    r = step**2/100
    theta = delta/10**6
    assert Q(1, 4)*step/2*step >= 10*r
    assert delta/100 > r and delta/24 > delta/100
    assert delta/10**5/(delta/100) == Q(1, 1000)
    assert delta/10**5/(1+Q(1, 10**8)) > theta
    assert Q(1, 1000)+Q(200, 10**4) < 1
    levels = ceil(2*10**6/delta)
    assert ceil(Q(3, 2)/theta) <= levels
    # log(10)<3, log(1/delta)<=1/delta throughout.
    log_r = 98*3+2/delta
    log_C = 4*3+1/delta
    assert log_r < 1000/delta
    assert (J+1)*log_r+levels*log_C < 10**52/delta**2
    assert N > max((J+3)*log_r, 10**52/delta**2+6+1/delta)
    B = ceil(10**53/delta**2)
    assert 2*(J+levels*B) < N
    tau = delta/1000
    assert tau < Q(5, 10**6)
    loss = delta**2/10**13
    assert min(tau/600, tau**2/10**7) >= loss
    assert (N//2)*loss > 40


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_weights()
    check_periods()
    check_insertion()
    for n in (3, 4, 8, 12, 30, 60, 200, 3000):
        for factor in (Q(1), Q(1, 7), Q(9, 10)):
            check_counts(factor/10**n)
    print("two envelopes, lag counts, 3000 insertions, 24 scale budgets passed")
