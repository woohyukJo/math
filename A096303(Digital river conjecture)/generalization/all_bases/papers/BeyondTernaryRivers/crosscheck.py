"""Different implementation of the finite inputs of BeyondTernaryRivers. Python 3.10+."""
if not __debug__:
    raise SystemExit("Assertions must be enabled")


def run(b):
    D = b-1

    def digit(x):
        assert x >= 0
        a = x
        while x:
            x //= b
            a -= D*x
        return a

    def high(x):
        # Candidates just before each aligned boundary and the endpoint.
        top = x + digit(x)
        unit = 1
        while unit <= x:
            if x//unit % b:
                y = x - x % unit - 1
                top = max(top, y+digit(y))
            unit *= b
        return top

    n = 400000
    s = [digit(i) for i in range(n+1)]
    g = [high(i) for i in range(220000)]
    print("base",b,flush=True)
    words = ([(1024,0,64,1062,1188),(1024,2,16384,2030,9210),
              (1024,3,65536,9210,84825)] if b==4 else
             [(1024,0,125,3177,3266),(512,2,3125,1163,3390),
              (1024,3,78125,6152,31643),(1024,4,390625,31643,165110)])
    for floor,c,width,start,peak in words:
        for prefix in (0,1):
            x = start
            for i in range(width):
                x = max(floor,g[x]+c-digit((prefix+1)*width-1-i))
                assert x <= peak
            assert x <= start or not prefix

    for h,r,peak in [((40 if b==4 else 80),4,155),(125,5,655)]:
        for c in range(D*4+1):
            # Work backwards, proving every allowed entry reaches only safe states.
            good = set(range(h+1))
            for t in reversed(range(b**r)):
                good = {x for x in range(peak+1)
                        if (y := x+s[x]-c-s[t]) < 0 or y in good}
                assert all(x in good for x in range(h+1))
        assert max(s[:h+1]) < D*4

    a = 5
    while a <= 16383:
        hi = min(16383,a+a//32)
        z = peak = 0
        for j in range(D*hi-1,-1,-1):
            z = max(0,max(D*hi-3,g[z]-1)-s[j])
            peak = max(peak,z)
        assert 0 < peak and peak+1 < 3*D*a
        r = peak+1
        for i in (1,2,3):
            r = i+g[max(0,r-1)]-D*a
        assert r <= -3
        a = hi+1

    # All strict pairs below b^5 include every translated short passage.
    for t in range(b**5):
        for y in range(t+1,b**5):
            v = y+s[y]+1-s[t]
            if v >= t+1:
                continue
            i = t+1
            size = 1
            while t//(b*size) != y//(b*size):
                size *= b
            stop = (t//size+2)*size
            while 0 <= v < i and i < stop:
                v += s[v]+1-s[i]
                i += 1
            assert i <= v < (t//(b*size)+1)*b*size and i < stop

    # No trajectory starting below the prefix may enter from below and
    # then stay strictly below the diagonal to a nonnegative endpoint.
    # Use bit flags for the nonnegative excesses instead of Python sets.
    values = []
    for i in range(b**8):
        flags = bytearray(max(8*D+1, max(values,default=0)+D*9+3))
        for x in values:
            y = x+s[x]+1-s[i]
            if 0 <= y <= i:
                flags[y] = 1
        for y in range(min(i+1,8*D-s[i])):
            flags[y] = 1
        values = [j for j,z in enumerate(flags) if z]
    assert not values

    for start in range(1,41):
        for v in range(start):
            i = start
            while 0 <= v < i:
                v += s[v]+1-s[i]
                i += 1
                assert i <= 300
            assert -20 <= v <= 350

    K = D*250-1
    t0,t1,upper,ends = ((16384,9871,1188,{314,492,511}) if b==4 else
                        (15625,12870,3266,{596}))
    # Trace individual starts, caching only already verified tails.
    ok = {(t1,y) for y in ends}
    for y in range(-(K//2),upper+1):
        t = t0
        path = []
        while (t,y) not in ok:
            assert t > t1
            path.append((t,y))
            t -= 1
            y = (y+s[y] if y>=0 else K-1-((-1-y)+s[-1-y]))-s[t]
        ok.update(path)
    print("independent checks passed", b, "signed transitions",len(ok)-len(ends),flush=True)


if __name__ == "__main__":
    for radix in (4,5):
        run(radix)
