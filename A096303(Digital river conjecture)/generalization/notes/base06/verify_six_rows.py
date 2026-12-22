"""Small-scale illustrations of the two physical paths in Six.Rows.

The Lean proof uses a large-scale hypothesis. These samples check sign
and clock conventions only, including one smaller exceptional scale.
"""


def sample(h,w):
    p = 6**h
    q = p//6
    i = q if w == 9 else 2*q+1
    sums = [0]*(6*p+1)
    for x in range(1,len(sums)):
        sums[x] = sums[x//6]+x%6
    n = (i+1)*p-1-w
    drift = p-5*h-4
    out = []
    resets = []
    while i < 5*p-1:
        high, low = divmod(n,p)
        n += sums[high]+sums[low]+drift
        v = (i+2)*p-1-n
        if v >= p:
            resets.append(i)
        else:
            i += 1
            if i%p == 0:
                x = (i+1)*p-1-n
                a = (x-i+3)*pow(3,i,5)%5
                out.append((x,a))
    return resets,out,n-5*p*p


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for h in (4, 5, 6, 7):
        a, left, u = sample(h, 9)
        b, right, v = sample(h, 11)
        print(h, a, b, left, right, u, v)
        if h == 4:
            assert u != v
            continue
        assert [r for _, r in left] == [2, 4, 3, 3]
        assert [r for _, r in right] == [3, 2, 4, 3]
        assert len(a) == 3 and len(b) == 4
        assert u == v == 84
