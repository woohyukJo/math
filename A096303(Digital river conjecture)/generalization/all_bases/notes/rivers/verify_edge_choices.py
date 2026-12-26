"""Arithmetic checks of the bundle switch and positive-edge contraction.

Only identities in finite examples are checked. No statistical rate or
claim about infinite paths is inferred from these calculations.
"""

from collections import Counter
from math import gcd


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def s(b, n):
    require(n >= 0)
    value = 0
    while n:
        n, z = divmod(n, b)
        value += z
    return value


def size(b, n):
    k = 0
    while n:
        k += 1
        n //= b
    return k


def slot(b, slopes, carry, target, R, width):
    power = b**R
    stride = b * power
    c = slopes[target]
    divisor = gcd(c, stride)
    z = (power - carry[target] - 1) % divisor + 1
    w = ((power - z - carry[target]) // divisor
         * pow(c // divisor, -1, stride // divisor)) % (stride // divisor)
    boundary = b**width
    while w+1 < boundary:
        low = [u + a*w for u, a in zip(carry, slopes)]
        high = [x + a for x, a in zip(low, slopes)]
        if all(x // boundary == y // boundary for x, y in zip(low, high)):
            delta = [s(b, x) - s(b, y) for x, y in zip(low, high)]
            require(delta[target] == (b-1)*R - s(b, z-1) - 1 - s(b, c-z))
            require(all(v >= -s(b, a) for v, a in zip(delta, slopes)))
            return w, [x // boundary for x in low], delta[0] % b
        w += stride // divisor
    raise AssertionError("no slot found")


def bundle(b):
    # Three rows, including nonunit slopes, all with three columns.
    m, n = 3, 3
    slopes = [b+1, 2*b, 1, b*b, 3, 1, 2*b, 1+b, b]
    carry = [b**(3*i) + i for i in range(m*n)]
    initial = carry[:]
    # Smaller than the general sufficient bound, checked directly below.
    R = 20*b+7
    R += (-2 - s(b, slopes[0]-1) - R) % b
    width = R+3+size(b, sum(slopes))
    vals, switched = [], set()
    for row in range(m):
        bins = {}
        for _ in range(b*b if row else 1):
            w, carry, r = slot(b, slopes, carry, n*row, R, width)
            bins.setdefault(r, []).append(len(vals))
            vals.append(w)
        if row:
            group = max(bins.values(), key=len)
            require(len(group) >= b)
            switched.update(group[:b])
        else:
            switched.add(0)
    scale = b**width
    before = after = 0
    for i in reversed(range(len(vals))):
        before = before * scale + vals[i]+1
        after = after * scale + vals[i]+int(i not in switched)
    boundary = scale**len(vals)
    delta = []
    for a, c, out in zip(slopes, initial, carry):
        x, y = c+a*before, c+a*after
        require(x//boundary == y//boundary == out)
        delta.append(s(b, y)-s(b, x))
    require(delta[0] % b == 1)
    require(all(sum(delta[n*i:n*i+j]) > 0 for i in range(m) for j in range(1, n)))
    return len(vals)


def bounds(b, n):
    D = b-1
    if n == 1:
        u = b*b-D
    elif n == 2:
        u = b*b-2*D
    else:
        u = b**(2*((n+1)//2)-1)-1-(n//2)*D
    return u, b**size(b, u+n*D)


def folds(b, n, stats):
    D = b-1
    u, block = bounds(b, n)
    origin = u + (b+1)*block
    vertices = [origin + j*D for j in range(n+1)]
    images = [z+s(b, z)+123 for z in vertices]
    require(max(images)-min(images) <= (n-1)*D)
    require(len({y % D for y in images}) == 1)
    # Enumerate all children of every rising edge independently.
    children = set()
    for i, x in enumerate(vertices[:-1]):
        gap = images[i+1]-images[i]
        if gap > 0:
            require(gap == (2 if x % b == 0 else 1)*D)
            children.update(range(images[i], images[i+1], D))
    require(len(children) <= n-1)
    stats["intervals"] += 1
    stats["edges"] += n


def removals(b, stats):
    # Some short families of roots for which one drift eliminates all
    # positive continuations. Unsuccessful trials have no infinite meaning.
    D = b-1
    for packet in ((0, 2), (3, 8, 25), (1000, 2003, 4001)):
        for d in range(1, 501, D):
            roots = set(packet)
            for j in range(1, 101):
                nxt = set()
                for x in roots:
                    p = x+s(b, x)+d
                    q = x+D+s(b, x+D)+d
                    nxt.update(range(p, q, D))
                roots = nxt
                if not roots:
                    stats["killed"] += 1
                    break
            if not roots:
                break
        else:
            stats["unresolved"] += 1


if __name__ == "__main__":
    stats = Counter()
    for b in range(2, 10):
        stats["slots"] += bundle(b)
    for b in range(3, 18):
        for n in range(1, 101):
            folds(b, n, stats)
        removals(b, stats)
    print(dict(stats))
