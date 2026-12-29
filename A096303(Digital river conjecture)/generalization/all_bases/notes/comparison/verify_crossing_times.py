"""Integer lower and upper bounds in CrossingTimes and DelayedWidth."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

S = 10**12
# Reciprocal maximum lambda, allowed width in hundredths, number of cuts,
# passes through the time inequalities, eligible delay weights.
CASES = (
    (10**4, 82, 180, 10, (5,)),
    (10**5, 86, 512, 10, (6, 7)),
    (10**6, 89, 2400, 16, (8, 9)),
    (4*10**6, 90, 4096, 16, (9, 10)),
)
MINIMUM = {5: 800, 6: 2500, 7: 8000, 8: 25000, 9: 75000, 10: 230000}


def up(a, b):
    return -(-a//b)


def exp_upper(x):
    return (1-x/16384)**(-16384)


@lru_cache(None)
def log_small(r):
    # log(1+r/65536) by the positive series in y=(x-1)/(x+1).
    y = S*r//(131072+r)
    t = y
    v = 0
    for j in range(13):
        v += 2*t//(2*j+1)
        t = t*y*y//(S*S)
    return v


def log_lower(x):
    assert x >= S
    s = (x//S).bit_length()-1
    digit = (x*65536)//(S << s)-65536
    return s*log_small(65536)+log_small(digit)


def potential(t):
    # At knot i this underestimates the integral on its right, in units 1/S.
    p = [0]*len(t)
    for k in range(len(t)-1, 0, -1):
        assert t[k] >= t[k-1]
        p[k-1] = p[k]+(t[k]-t[k-1])//k
    return p


def improve(t, loss):
    p = potential(t)
    q = [x-y for x, y in zip(t, p)]
    # Each interval is treated by linear interpolation between its two
    # outward-rounded endpoints for x - Phi(x).
    new = [0]
    i = 0
    for old in t[1:]:
        target = new[-1]-loss
        while q[i+1] < target:
            i += 1
        assert q[i] <= target <= q[i+1]
        delta = t[i+1]-t[i]
        if delta:
            x = t[i]+delta*(target-q[i])//(q[i+1]-q[i])
        else:
            x = t[i]
        new.append(max(old, x))
    assert new[-1] == t[-1]
    return new


def allowed(v, denominator, size, passes):
    # exp(-v) rounded down and a lower bound for 1-exp(-b*lambda).
    r = sum((-v)**j/factorial(j) for j in range(12))
    b = (r*Q(999999, 10**6)*S)//1
    loss = up(2*S, denominator)
    t = [log_lower(S+k*b)-k*loss for k in range(size+1)]
    assert t[0] == 0 and 2*t[-1]+loss < 18*S
    for _ in range(passes):
        t = improve(t, loss)
    return potential(t)[0]


def constants():
    assert (1+Q(18, 8192))**8192 > 10**6
    assert Q(999999, 10**6)*5000 > exp_upper(Q("3.6"))
    assert 1-Q(".32")+(1-Q(".90")/8192)**8192 > 1+Q(1, 10**6)
    assert Q(".90")/18 < Q(".139")
    for a, m in MINIMUM.items():
        assert Q(999999*m, 10**6*a) > exp_upper(Q(a))
        assert Q(a, m) <= Q(1, 160)
    assert Q(10**6, 999999*160)+exp_upper(Q("-.41"))+exp_upper(Q("-1.12")) < 1


def check(case):
    denominator, cap, size, passes, choices = case
    assert S % denominator == 0
    bound = Q(cap, 100)
    least = 2*S
    for j in range(cap):
        # mu=lambda*m is in [j/100,(j+1)/100].
        mu = Q(j+1, 100)
        def width(a):
            z = max(mu, Q(MINIMUM[a], denominator))
            assert z <= a
            return Q("1.94")*z/a+Q(6, denominator)
        entry = min(width(a) for a in choices)
        assert entry < Q(".32")
        time = allowed(bound-Q(j, 100), denominator, size, passes)
        difference = time-up(entry.numerator*S, entry.denominator)-S//denominator
        assert difference > bound*S, (case, j, difference)
        least = min(least, difference)
    print("lambda cap, width cap, minimum lower time in millionths",
          Q(1, denominator), bound, least//10**6, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    for item in CASES:
        check(item)
