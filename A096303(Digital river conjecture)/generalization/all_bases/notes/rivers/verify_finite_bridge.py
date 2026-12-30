"""Finite examples for the digit identities in FiniteBridge.

The proof treats arbitrary finite sets. Huge powers in the two placements
are handled symbolically, not constructed by this script.
"""
from math import gcd


def digit_sum(x, b):
    assert x >= 0
    result = 0
    while x:
        x, digit = divmod(x, b)
        result += digit
    return result


def reduced(i, b):
    assert i > 0
    while i%b == 0:
        i //= b
    return i


def slots(b, n, j):
    assert 1 <= j <= n and j%b
    r = n.bit_length()
    t = gcd(j, b**r)
    k = j//t
    assert gcd(k, b) == 1
    top = b**(2*r)
    inv = pow(k, -1, b*top)
    u = (top-1)//k
    w0 = b**(r-1)//(t//gcd(t, b))
    w1 = b**r//t
    z0, z1 = [u+top*((w-1)*inv%(b*top)) for w in (w0, w1)]
    return (z0+1, z1), (z0, z1+1)


def test_slots():
    count = 0
    for b in range(2, 37):
        for n in (3, 12, 65):
            for j in range(1, n+1):
                if j%b == 0:
                    continue
                plus, minus = slots(b, n, j)
                for i in range(1, n+1):
                    a = sum(digit_sum(i*x, b) for x in plus)
                    c = sum(digit_sum(i*x, b) for x in minus)
                    assert a-c == (b-1)*(reduced(i, b)%j == 0)
                    count += 1
    print("Divisibility slot identities", count)


def realize(b, targets, height):
    """Return a multiplier with baseline (b-1)*height."""
    n = len(targets)
    coeff = {}
    pos = []
    neg = [0]
    for j in range(1, n+1):
        if j%b == 0:
            assert targets[j-1] == targets[j//b-1]
            continue
        diff = targets[j-1]-sum(c for d, c in coeff.items() if j%d == 0)
        coeff[j] = diff
        assert diff%(b-1) == 0
        p, m = slots(b, n, j)
        if diff < 0:
            p, m = m, p
        pos.extend(p*(abs(diff)//(b-1)))
        neg.extend(m*(abs(diff)//(b-1)))
    pad = b**n.bit_length()
    blocks = list(pos)
    for i, x in enumerate(neg):
        need = pad*n*x+n
        r = 1
        while b**r <= need:
            r += 1
        if i+1 == len(neg):
            assert height >= r
            r = height
        blocks.append(b**r-1-pad*x)
        height -= r
    assert height == 0
    z = 0
    for x in blocks:
        field = 1
        while field <= n*x:
            field *= b
        z = z*field+x
    assert z > 0 and z%(b-1) == 0
    return z


def test_realization():
    count = 0
    for b in (3, 4, 6, 10, 12, 15, 18, 24):
        for n in (5, 13):
            values = [(b-1)*(reduced(i, b)%5-2) for i in range(1, n+1)]
            for height in (1800, 1801):
                z = realize(b, values, height)
                for i, value in enumerate(values, 1):
                    assert digit_sum(i*z, b) == height*(b-1)+value
                    count += 1
    print("Prescribed signed digits", count)


def test_pairs():
    count = 0
    for b in range(3, 33):
        d = b-1
        def step(z):
            return z+digit_sum(z, b)+1
        for u in range(2*b):
            for h in (1, 2, 3, 7, 15, 37):
                delta = h*d
                l, r = divmod(delta+1+digit_sum(delta-1, b), d)
                assert not r and delta < b**l
                gamma = 1+step(u)%d
                while gamma*b**l <= step(u) or gamma%b == 0:
                    gamma += d
                shift = gamma*b**l-1-step(u)
                assert shift >= 0 and shift%d == 0
                assert step(step(u)+shift) == step(step(u)+shift+delta)
                count += 1
    print("Single carry equalities", count)

def example(b, coeff, tau_max, length):
    """Work in the separated low digits before W and the baseline are chosen."""
    d = b-1
    odd, twos = d, 0
    while odd%2 == 0:
        odd //= 2
        twos += 1
    assert odd > 1
    cycle = [1]
    while 2*cycle[-1]%odd != 1:
        cycle.append(2*cycle[-1]%odd)
    period = len(cycle)
    K = period+2
    q, Q = 1, b
    while Q < 4*length+tau_max+4:
        q, Q = q+1, Q*b
    n = b*Q-1
    local = 2-coeff+100*d
    R = 1-local+200*d
    s = lambda z: digit_sum(z, b)
    F = lambda z: z+s(z)
    t = [1+(i*i+2*i+1)%tau_max for i in range(length)]
    z = [cycle[i%period] for i in range(length)]
    w = [(1-coeff-t[i]-z[i])%odd+d*(i+1) for i in range(length)]
    k = [period-i%period for i in range(length)]
    a = [K-i for i in k]
    state = [R+coeff+F(x)+s(u) for x, u in zip(w, t)]
    active = set(range(length))
    schedule = set()
    for i in range(length):
        top = n-tau_max-4*i
        j = next(j for j in range(top, top-3, -1) if j%b and (j-1)%b)
        assert j-1 > Q+1
        schedule.add(j)
    plans = {}
    j = n
    while j > Q+1 and active:
        if j not in schedule:
            for i in active:
                u = t[i]-1-(n-j)
                state[i] = F(state[i])+(local+coeff+s(u-1) if u >= 1 else 0)
            j -= 1
            continue
        small = min(F(state[i]) for i in active)
        winners = {i for i in active if F(state[i]) == small}
        assert len({k[i] for i in winners}) == 1
        gamma = small%d+1
        plans[j] = (small, gamma, winners)
        active -= winners
        for i in active:
            state[i] = F(F(state[i])-small-1)+2*gamma
        j -= 2
    assert not active
    start = d*(2+sum(x+1 for x, _, _ in plans.values()))
    low = {}
    j, copies = n, 0
    while j:
        if j in plans:
            small, gamma, winners = plans[j]
            for i, x in low.items():
                u = F(x)+s((n-j)*d)-small-1
                assert u >= 0
                low[i] = F(u)+s((n-j+1)*d)+2*gamma
            for i in winners:
                low[i] = start+2*gamma-2
            j -= 2
            continue
        for i, x in low.items():
            low[i] = F(x)+s((n-j+copies*n)*d)+s(copies*d)
        if j == Q+1:
            copies += q
        if reduced(j, b) == 1:
            copies -= 1
        j -= 1
    assert len(low) == length and copies == -1
    cut = d
    while cut <= d*max(low.values()):
        cut *= b
    row = (q+1)*K+twos+4*length+4
    at_row = []
    for i, x in low.items():
        assert (x+pow(2, n+1, odd)*z[i])%odd == 0
        y = cut-1-x
        for _ in range(row-a[i]):
            y = F(y)+1
        at_row.append(y)
    assert len({y%d for y in at_row}) == 1
    return len(plans)


def examples():
    count = 0
    for b in (4, 6, 7, 8, 10, 12, 13, 16, 20, 24, 30):
        for coeff in (-3, 0, 5):
            for tau in (1, 4, 11):
                count += example(b, coeff, tau, 7)
    print("Assignments in separated-digit examples", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    test_slots()
    test_realization()
    test_pairs()
    examples()
