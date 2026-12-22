"""Additional local data for a shorter base-nine route.
All integer bounds here are independent of the main base-nine checker.
"""
if not __debug__:
    raise SystemExit("Enable assertions")


def digit(n):
    assert n >= 0
    ans = 0
    while n:
        n,r = divmod(n,9)
        ans += r
    return ans


def upper():
    # At i=9^j+t and pivot 9^10, z=v-9^10 satisfies z=t mod 8.
    # Entering at t>=100, z<=80. Each subsequent clock can restart at <=80.
    B = 80
    hi = B
    for t in range(100,6561):
        C = max(x+digit(x) for x in range(t%8,B+1,8))
        B = max(80,C+1-digit(t))
        hi = max(hi,B)
    assert hi<=819 and B<=80
    print("late envelope", hi, B)
    return hi


def lower():
    # y=9^10-1-v. In the last 1024 steps before 9^(j+1),
    # l=remaining steps-1, y=l mod 8. Smallest j of interest is 10.
    # For y<0:  y' = y + 8(j+1)-2-s(-1-y)-s(l).
    # For y>=0: y' = y + 8(j+1-10)-1+s(y)-s(l).
    low = -820
    smallest = low
    for l in reversed(range(1024)):
        z = low+(l-low)%8
        def before_cost(y):
            if y<0:
                return y+86-digit(-1-y)
            return y+7+digit(y)
        # Only nonnegative states <= best can improve best.
        best = before_cost(z)
        for y in range(z+8,max(0,best+1),8):
            best=min(best,before_cost(y))
        low=best-digit(l)
        smallest = min(smallest,low)
    print("terminal lower envelope",low,smallest)
    assert low>=8500 and smallest>=-820


def pivot():
    x=531533
    assert max(y+digit(y) for y in range(x-56,x+1))<=x+7
    # Earlier values have at most seven base-9 digits.
    assert x<9**7


def reduced():
    s=[digit(i) for i in range(20000)]
    G=[0]*len(s)
    for x in range(1,len(G)):
        G[x]=max(G[x-1],x+s[x])
    for c,B,U in [(0,6751,6998),(1,6998,8581)]:
        for off in [0,1]:
            x=B
            for j in reversed(range(729)):
                x=max(6561,G[x]+c-off-s[j])
                assert x<=U
            assert off==0 or x<=B
    S=set(range(-3199,6999))
    total=0
    for t in reversed(range(682,6561)):
        total+=len(S)
        S={x+(s[x] if x>=0 else 6399-s[-1-x])-s[t] for x in S}
    assert S=={6544}
    print("k=800",total,S)


if __name__=="__main__":
    upper()
    lower()
    pivot()
    reduced()
