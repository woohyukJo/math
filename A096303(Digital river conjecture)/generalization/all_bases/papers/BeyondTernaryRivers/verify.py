"""Finite inputs to BeyondTernaryRivers.tex. Python 3.10+, no external packages."""
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def prepare(radix):
    global b, D, s, G
    b, D = radix, radix - 1
    n = max(400000, b**8)
    s, G = [0]*(n+1), [0]*(n+1)
    for i in range(1, n+1):
        s[i] = s[i//b] + i % b
        G[i] = max(G[i-1], i+s[i])


def reverse():
    rows = {
        4: [(1024,0,3,1062,1188), (1024,2,7,2030,9210),
            (1024,3,8,9210,84825)],
        5: [(1024,0,3,3177,3266), (512,2,5,1163,3390),
            (1024,3,7,6152,31643), (1024,4,8,31643,165110)]
    }
    for H, c, a, B, bound in rows[b]:
        for extra in (1,0):
            y = peak = B
            for j in reversed(range(b**a)):
                y = max(H,G[y]+c-extra-s[j])
                peak = max(peak,y)
            assert peak <= bound and (not extra or y <= B)
            print("reverse", H,c,a,B,extra,y,peak)


def forward():
    # States at most H can be injected at any time. Discard them from S
    # because all of them will be available at the next step anyway.
    for H, a, cap in [((40 if b == 4 else 80),4,155), (125,5,655)]:
        low = set(range(H+1))
        stop = max(s[:H+1])
        peak = H
        for c in range(stop+1):
            S = set()
            for j in range(b**a):
                cost = s[j]+c
                S = {x+s[x]-cost for x in S | low if x+s[x]-cost > H}
                if S:
                    peak = max(peak,max(S))
            assert not S, (H,c,S)
        assert peak <= cap
        print("forward", H,a,stop,peak)


def carry():
    # A longer injection list and a larger k give upper bounds.
    lo = 5
    groups = 0
    while lo < 16384:
        hi = min(16383,lo+lo//32)
        R = M = 0
        for j in reversed(range(D*hi)):
            R = max(D*hi-2, G[max(0,R-1)])-s[j]
            M = max(M,R)
        assert 0 < M < 3*D*lo
        u = 1+G[M-1]-D*lo
        v = 2+G[max(0,u-1)]-D*lo
        w = 3+G[max(0,v-1)]-D*lo
        assert w <= -3, (lo,hi,M,u,v,w)
        groups += 1
        lo = hi+1
    print("large carries",groups)


def small():
    count = 0
    for k in range(1,5):
        L = b**k
        for d in range(1,b):
            C = d*L
            for u in range(1,min(L,D*k)+1):
                for z in range(min((b-d)*L,D*k+1)):
                    i,x = C-u,C+z
                    i,x = i+1,x+s[x]+1-s[i]
                    if x >= i:
                        continue
                    count += 1
                    while x < i:
                        assert 0 <= x < b*L and i+1 < C+L
                        i,x = i+1,x+s[x]+1-s[i]
                    assert i < C+L and x < b*L
    print("small losses",count)


def cap():
    S = set()
    for i in range(b**8):
        # Negative input can inject any nonnegative value up to
        # 8*D-1-s(i). Strictly below the diagonal means output <= i.
        S = set(range(min(i+1,8*D-s[i]))) | {
            x+s[x]+1-s[i] for x in S if 0 <= x+s[x]+1-s[i] <= i}
    assert not S
    print("cap",b**8,"no nonnegative survivor")


def early():
    S = set()
    for i in range(1,300):
        if i <= 40:
            S.update(range(i))
        S = {x+s[x]+1-s[i] for x in S}
        assert all(-20 <= x <= 350 for x in S)
        S = {x for x in S if 0 <= x < i+1}
        if not S and i >= 40:
            break
    assert not S
    print("early exits by",i+1)


def base():
    K = D*250-1
    n, stop, hi, expected = {
        4:(7,9871,1188,{314,492,511}),
        5:(6,12870,3266,{596})}[b]
    states = set(range(-(K//2),hi+1))
    starts = len(states)
    for i in reversed(range(stop,b**n)):
        states = {x+(s[x] if x>=0 else K-s[-1-x])-s[i] for x in states}
    assert states == expected, states
    print("base",K,starts,stop,sorted(states))


if __name__ == "__main__":
    for radix in (4,5):
        print("Base", radix, flush=True)
        prepare(radix)
        for check in (reverse,forward,carry,small,cap,early,base):
            check()
    print("All checks passed.")
