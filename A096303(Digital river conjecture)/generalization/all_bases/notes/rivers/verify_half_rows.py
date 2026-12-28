"""Outward rounded certificate for HalfRows. Only integer tests decide acceptance."""
from collections import Counter
from functools import lru_cache
from math import floor, log
from verify_zero_lead_rows import cycles, search


# A float can suggest a parameter. Only the integer inequalities below use it.
U = 10**20
F = 10**10


def ceildiv(x, y):
    return -(-x//y)


@lru_cache(maxsize=15000)
def bounds(r, k):
    """Enclose U*(r/U)^k with directed rounding at each multiplication."""
    assert 0 < r < U and k >= 0
    low = high = U
    a = c = r
    while k:
        if k & 1:
            low, high = low*a//U, ceildiv(high*c, U)
        k //= 2
        if k:
            a, c = a*a//U, ceildiv(c*c, U)
    return low, high


def get_weights(b, G):
    P0, P1 = G+(3*b+7)//8-1, b*b-2*(b-1)-G
    lo, hi = 0., 1.
    for _ in range(52):
        q = (lo+hi)/2
        if (1-q**b)*q**P0 >= 1-q:
            hi = q
        else:
            lo = q
    s = floor(U*(hi+1e-11))
    r = floor(U*(1-log(b)/P1))
    for q in (r, s):
        assert (U-bounds(q, b)[1])*bounds(q, P0)[0] >= U*(U-q)
        assert b*bounds(q, P1)[1] < U
    return r, s


def transition(b, j, a, G, r, s):
    """Return the new integer allowance, 0 for the narrow final step."""
    Amax = 39*b//50+1
    if a+j <= Amax:
        if j == 1:
            return 0
        d = b-j
    else:
        # Largest certified time prefix before the hold.
        def earlier(k):
            return ((bounds(r, j)[0]-bounds(r, b)[1])*bounds(r, a-G)[0]
                    > (U-bounds(r, k)[0])*U)
        lo, hi = 0, b-j
        while hi-lo > 1:
            mid = (lo+hi)//2
            if earlier(mid):
                lo = mid
            else:
                hi = mid
        d = lo
        if not d or not earlier(d):
            return b
    if G+d < a:
        return b
    target = bounds(s, G+d-a)[1]*(U-bounds(s, b-d)[0])

    def smaller(k):
        return target < U*(U-bounds(s, k)[1])
    lo, hi = 0, b
    while hi-lo > 1:
        mid = (lo+hi)//2
        if smaller(mid):
            hi = mid
        else:
            lo = mid
    return hi


def program(b, L, G, initial=None):
    """One common coefficient, and the same number of cells at all phases."""
    assert 2 <= G <= b//2+3
    r, s = get_weights(b, G)
    if initial is None:
        initial = b//2+1
    for k in range(2, 22):
        A = b//2+3+L+k-1
        if A > 39*b//50+1 or L+k >= b:
            break
        j = initial
        for p in range(k-1):
            j = transition(b, j, A-p, G, r, s)
            if j >= b:
                break
            if j == 0:
                return A, L+k
    return None


def full_period(b, c, G):
    # PhaseCharge, (4) and its last section. exp(t) <= (2+t)/(2-t).
    n = len(c)
    mass = sum(min(d, b-1-d) for d in c)
    return 45*b*mass*(2*b-n+1) >= (100*(G-1)+114)*(b-1)*n*(2*b+n-1)


def loss_check(b, c, G, steps=32):
    """Lower bound the unavoidable accumulated loss in each short phase string."""
    D = b-1
    # Functions of the low state digit alone.
    psi = [min(2*b, 3*u) for u in range(b)]
    powers = {}
    for e in range(-2*b, 3*b+1):
        h, j = (D, b) if e >= 0 else (b, D)
        powers[e] = ceildiv(F*h**abs(e), j**abs(e))

    def edges(d, u):
        result = []
        for k in (0, 1, 2):
            y = (u+k-1-d) % D
            for v in (y, y+D):
                if v >= b or b*k+u <= v:
                    continue
                e = b*(k-1)+2*u-v
                cost = (2*b*k+psi[u]-psi[v])*powers[e]
                loss = F-ceildiv(cost, 2*b)
                assert loss >= 0
                result.append((v, loss))
        return result

    edges_by_phase = [[edges(d, u) for u in range(b)] for d in c]
    start = [[0]*b for _ in c]
    for t in range(1, steps+1):
        rows = []
        for w, z in zip(edges_by_phase, start[1:]+start[:1]):
            disc = [D*v//b for v in z]
            other = 264*F//1000+min(disc)
            rows.append([min([other]+[loss+disc[v] for v, loss in moves])
                         for moves in w])
        start = rows
        gain = min(map(min, rows))
        # (1-E)*(D/b)^(G-2) > 1-gain/(t F), E <= 2/b+9/b^2.
        if (b*b-2*b-9)*D**(G-2)*t*F > b**G*(t*F-gain):
            return t
    return None


def base_test(b, stats):
    D = b-1
    C = list(cycles(b))
    if not C:
        stats["empty"] += 1
        return
    L = search(b, C)
    assert 1 <= L < b
    R = (D-1).bit_length()
    baseline = (431*b-1140*R)//(1000*R)+1
    G = baseline
    while not (result := program(b, L, G)):
        G += 1
        assert G <= b//2+3
    if G == baseline:
        stats["direct"] += 1
    else:
        stats["refined"] += 1
        for c in C:
            if full_period(b, c, G):
                stats["periods"] += 1
                continue
            t = loss_check(b, c, G)
            assert t, (b, c[0], len(c), G, L)
            stats["digit paths"] += 1
            stats["maximum path length"] = max(stats["maximum path length"], t)
    A, total = result
    assert A-total+1 == b//2+3
    stats["longest table run"] = max(stats["longest table run"], L)
    stats["most cells"] = max(stats["most cells"], total)
    return A, total, G


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    counts = Counter()
    for base in range(128, 4096):
        base_test(base, counts)
    print(dict(counts))
