"""All floors in the exact count identity and the error of ProfileTransfer."""
from fractions import Fraction as Q
from random import Random

from verify_transport_cost import signed


def staircase(x, b, J):
    return sum(x//b**j for j in range(J))


def cases():
    rng = Random(153664)
    for _ in range(6000):
        b, J = rng.randrange(4, 95), rng.randrange(2, 7)
        D, R = b-1, b**(J-1)
        gamma = Q(b, D)-Q(1, D*R)
        delta = rng.randrange(-2*b, 2*b+1)
        i = rng.randrange(R*b)
        x = rng.randrange(-R*b*b, R*b*b)
        w = x+D*rng.randrange(-9, 10)
        d = (x-i-delta) % D
        k = (x-i-delta-d)//D
        t, X = Q(i, b), Q(x, b*b)
        H = (delta+(t-X)/R)/D
        assert abs(H-Q(delta, b)) <= Q(4, D)
        z = gamma*(t-X)+H-staircase(t, b, J)+Q(d, D)
        m = x//(b*b)+sum(w//b**j for j in range(3, J+2))
        rhs = 2*d//D-z//1-m
        out = w+signed(w, b, J+1)+1-delta-signed(i, b, J)
        num = out-(i+1)-delta-2*d % D
        assert num % D == 0
        diff = num//D-k-rhs
        assert diff == (w+signed(w, b, 2)-x-signed(x, b, 2))//D
        assert diff*(w-x) >= 0
        assert staircase(X-Q(9, b), b, J) <= m <= staircase(X+Q(9, b), b, J)
        # A translated profile and the unit-speed line have the same cost.
        h = rng.randrange(1, b)
        shift = Q(h, b)
        z = Q(rng.randrange(1, 3*b*R), 3*b*R)
        def phase(u):
            return sum((b**j*u) % 1 for j in range(J))
        assert phase(z)-phase(z-shift) == shift - int(z < shift)
        at = rng.randrange(1, R+1)
        jump = sum(int(at % b**j == 0) for j in range(J))
        assert staircase(at, b, J)-staircase(at-Q(1, 9), b, J) == jump
        assert 1 <= jump <= J


def constants(B, P):
    E = Q(1, 4*P)+Q(80, B)
    theta = 9*E
    start = theta+Q(20, B)
    g = start+Q("17.01")*E
    eta = Q(19, P)+Q(3200, B)
    assert Q(9, P)+g+theta < eta*(1-Q(1, B))
    assert 6+7+Q(".01")+1 < 16
    assert 4+11+44 < 80
    assert start > Q(70, B) and g < Q(".001")
    return g, eta


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cases()
    for p, r in [(28, 170), (30, 90)]:
        G, cost = constants(2**p, 2**20)
        assert 10*G < Q(r, 10**6)
        print("order, gap and cost in billionths",
              p, -(-G*10**9//1), -(-cost*10**9//1))
